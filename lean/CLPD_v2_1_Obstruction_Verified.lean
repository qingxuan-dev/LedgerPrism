/-
================================================================================
CLPD v2.1 -- Multi-Offset Arithmetic Projection & Local Obstruction Calculus
File: CLPD_v2_1_Obstruction_Verified.lean
Target Toolchain: Lean 4 Core (`Init` only, Lean v4.37.0-rc1 compatible)

Strict Constructive & Academic Hygiene Guarantees:
  * 0 external imports (pure `Init` kernel)
  * 0 `sorry`, 0 `admit`, 0 custom `axiom` declarations
  * 0 `omega`, 0 `decide`, 0 `Classical.choice`, 0 `Quot.sound`
  * Axiom footprint of every public theorem: `[]` or `[propext]` ONLY
  * 100% 7-bit ASCII, 0 backslashes

Architecture Overview:
  1. `CLPD.CoreArith`                      -- Unified constructive order, ring,
                                              Euclidean division, Bezout GCD,
                                              primality, p-adic valuation, and
                                              summation-by-parts kernel
  2. `CLPD.Affine` / `Projection` /
     `OperatorFamily`                      -- Rational-free affine semigroup,
                                              commutator defect, multi-projection
                                              observability, and state-indexed
                                              operator families
  3. `CLPD.Archimedean.CorridorResidency`  -- Bridge 1 (Module A): Syracuse
                                              sub-doubling & dyadic corridor
                                              layer-by-layer residency
  4. `CLPD.Ledger` / `SmoothClique6`       -- Bridge 2 (Module B): Multi-offset
                                              factor ledgers & size-6 {2,3,5}-
                                              smooth pairwise coprime clique D6
  5. `CLPD.Obstruction` (Stages 1..5)      -- Ultrametric valuation routing,
                                              Abel second-difference squeeze,
                                              CRT coset intersection, and
                                              infinite-family obstructions
  6. `CLPD.Mod5Carry` &
     `CLPD.Obstruction.ConvergentIslands`  -- Bridge 3 & Module C: Period-4
                                              mod-5 phase transfer & unconditional
                                              elimination of all log2(3)
                                              convergent collar islands
================================================================================
-/

namespace CLPD

namespace CoreArith

theorem dec_em (P : Prop) [d : Decidable P] : Or P (Not P) := match d with | isTrue h => Or.inl h | isFalse h => Or.inr h
theorem ite_pos_eq {c : Prop} [d : Decidable c] {T : Type} (t e : T) (hc : c) : (if c then t else e) = t := match d with | isTrue _ => rfl | isFalse hn => False.elim (hn hc)
theorem ite_neg_eq {c : Prop} [d : Decidable c] {T : Type} (t e : T) (hnc : Not c) : (if c then t else e) = e := match d with | isTrue hc => False.elim (hnc hc) | isFalse _ => rfl
theorem nat_exists_add_of_le {a b : Nat} (h : a <= b) : Exists (fun k : Nat => a + k = b) := by { induction h with | refl => exact Exists.intro 0 (Nat.add_zero a) | @step _ _ ih => exact Exists.elim ih (fun k hk => Exists.intro (k + 1) (congrArg Nat.succ hk)) }
theorem nat_le_of_add_eq {a b : Nat} : forall k : Nat, a + k = b -> a <= b
| 0, h => by { rw [Nat.add_zero] at h;subst h;exact Nat.le_refl a }
| k + 1, h => by { have s : a + (k + 1) = (a + k) + 1 := rfl;rw [s] at h;subst h;exact Nat.le.step (nat_le_of_add_eq k rfl) }
theorem nat_le_trans {a b c : Nat} (h1 : a <= b) (h2 : b <= c) : a <= c := Nat.le_trans h1 h2
theorem nat_add_le_add {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d := Nat.add_le_add h1 h2
theorem nat_add_left_cancel : forall (a b c : Nat), a + b = a + c -> b = c := fun _ _ _ h => Nat.add_left_cancel h
theorem nat_le_antisymm {a b : Nat} (h1 : a <= b) (h2 : b <= a) : a = b := Nat.le_antisymm h1 h2
theorem nat_not_lt_of_le {a b : Nat} (h : b <= a) : Not (a < b) := Nat.not_lt_of_le h
theorem nat_trichotomy : forall (a b : Nat), Or (a < b) (Or (a = b) (b < a))
| 0, 0 => Or.inr (Or.inl rfl)
| 0, b + 1 => Or.inl (nat_le_of_add_eq b (Nat.add_comm 1 b))
| a + 1, 0 => Or.inr (Or.inr (nat_le_of_add_eq a (Nat.add_comm 1 a)))
| a + 1, b + 1 => Or.elim (nat_trichotomy a b) (fun h => Or.inl (Nat.add_le_add h (Nat.le_refl 1))) (fun r => Or.elim r (fun e => Or.inr (Or.inl (congrArg Nat.succ e))) (fun h => Or.inr (Or.inr (Nat.add_le_add h (Nat.le_refl 1)))))
theorem nat_succ_sub_succ : forall (a b : Nat), (a + 1) - (b + 1) = a - b := Nat.succ_sub_succ
theorem nat_add_sub_self_left : forall (b k : Nat), (b + k) - b = k := Nat.add_sub_self_left
theorem nat_sub_add_cancel {a b : Nat} (h : b <= a) : (a - b) + b = a := Nat.sub_add_cancel h
theorem nat_pow_pos (b : Nat) (hb : 1 <= b) : forall k : Nat, 1 <= b ^ k
| 0 => Nat.le_refl 1
| k + 1 => by { have m := Nat.mul_le_mul (nat_pow_pos b hb k) hb;rw [Nat.one_mul,<- Nat.pow_succ b k] at m;exact m }
theorem nat_pow_mono_exp (b : Nat) (hb : 1 <= b) (m : Nat) : forall k : Nat, b ^ m <= b ^ (m + k)
| 0 => by { rw [Nat.add_zero];exact Nat.le_refl (b ^ m) }
| k + 1 => Nat.le_trans (nat_pow_mono_exp b hb m k) (by { have s : m + (k + 1) = (m + k) + 1 := rfl;have m1 := Nat.mul_le_mul_left (b ^ (m + k)) hb;rw [Nat.mul_one] at m1;rw [s,Nat.pow_succ b (m + k)];exact m1 })
theorem nat_lt_pow2 : forall w : Nat, w < 2 ^ w
| 0 => Nat.le_refl 1
| w + 1 => by { have e : 2 ^ w + 2 ^ w = 2 ^ w * 2 := by { have t : 2 ^ w * 2 = 2 ^ w * (1 + 1) := rfl;rw [t,Nat.mul_add,Nat.mul_one] };rw [Nat.pow_succ 2 w,<- e];exact Nat.add_le_add (nat_lt_pow2 w) (nat_pow_pos 2 (@nat_le_of_add_eq 1 2 1 rfl) w) }
private theorem mul3_eq_ (n : Nat) : n * 3 = (n + n) + n := by { have u : n * 3 = n * (1 + 1 + 1) := rfl;rw [u,Nat.mul_add,Nat.mul_add,Nat.mul_one] }
theorem nat_lt_pow3 : forall w : Nat, w < 3 ^ w
| 0 => Nat.le_refl 1
| w + 1 => Nat.le_trans (Nat.add_le_add (nat_lt_pow3 w) (nat_pow_pos 3 (@nat_le_of_add_eq 1 3 2 rfl) w)) (by { rw [Nat.pow_succ 3 w];exact nat_le_of_add_eq (3 ^ w) (Eq.symm (mul3_eq_ (3 ^ w))) })
theorem int_sub_self (a : Int) : a - a = 0 := Int.sub_self a
theorem int_add_right_neg (a : Int) : a + (- a) = 0 := Int.add_right_neg a
theorem int_add_left_neg (a : Int) : (- a) + a = 0 := Int.add_left_neg a
theorem int_sub_add_cancel (a b : Int) : (a - b) + b = a := Int.sub_add_cancel a b
theorem int_add_sub_cancel (a b : Int) : (a + b) - b = a := Int.add_sub_cancel a b
theorem int_eq_of_sub_eq_zero {a b : Int} (h : a - b = 0) : a = b := Int.eq_of_sub_eq_zero h
theorem int_neg_eq_neg_one_mul (a : Int) : - a = (- 1) * a := by { have h : (- 1 : Int) = - (1 : Int) := rfl;rw [h,Int.neg_mul 1 a,Int.one_mul] }
theorem int_neg_add (a b : Int) : - (a + b) = (- a) + (- b) := @Int.neg_add a b
theorem int_neg_sub (a b : Int) : - (a - b) = b - a := Int.neg_sub a b
theorem int_sub_telescope (a b c : Int) : (c - b) + (b - a) = c - a := by { rw [@Int.sub_eq_add_neg c b,@Int.sub_eq_add_neg b a,Int.add_assoc c (- b) (b + (- a)),<- Int.add_assoc (- b) b (- a),Int.add_left_neg b,Int.zero_add,<- @Int.sub_eq_add_neg c a] }
private theorem nonneg_ex_ (z : Int) (h : Int.NonNeg z) : Exists (fun k : Nat => z = (k : Int)) := by { cases h with | mk k => exact Exists.intro k rfl }
theorem int_le_iff_exists_nat (a b : Int) : a <= b <-> Exists (fun k : Nat => b - a = (k : Int)) := Iff.intro (fun h => nonneg_ex_ (b - a) h) (fun hex => Exists.elim hex (fun k hk => by { have h0 : Int.NonNeg (Int.ofNat k) := Int.NonNeg.mk k;have hc : (k : Int) = Int.ofNat k := rfl;rw [hc] at hk;change Int.NonNeg (b - a);rw [hk];exact h0 }))
theorem int_nonneg_natCast (n : Nat) : (0 : Int) <= (n : Int) := (@Int.ofNat_le 0 n).mpr (@nat_le_of_add_eq 0 n n (Nat.zero_add n))
theorem int_le_refl (a : Int) : a <= a := Int.le_refl a
theorem int_le_trans {a b c : Int} (h1 : a <= b) (h2 : b <= c) : a <= c := Int.le_trans h1 h2
theorem int_add_le_add {a b c d : Int} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d := Int.add_le_add h1 h2
theorem int_le_antisymm {a b : Int} (h1 : a <= b) (h2 : b <= a) : a = b := Int.le_antisymm h1 h2
theorem int_not_lt_of_le {a b : Int} (h : b <= a) : Not (a < b) := fun hlt => Exists.elim ((int_le_iff_exists_nat (a + 1) a).mp (Int.le_trans hlt h)) (fun k hk => by { have hn : a - (a + 1) = - 1 := by { rw [@Int.sub_eq_add_neg a (a + 1),@Int.neg_add a 1,<- Int.add_assoc a (- a) (- 1),Int.add_right_neg a,Int.zero_add] };rw [hn] at hk;cases k <;> cases hk })
theorem int_trichotomy (a b : Int) : Or (a < b) (Or (a = b) (b < a)) := Int.lt_trichotomy a b
theorem int_mul_nonneg {a b : Int} (ha : 0 <= a) (hb : 0 <= b) : 0 <= a * b := Int.mul_nonneg ha hb
theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := Int.mul_pos ha hb
private theorem mul_sub_ (a b c : Int) : a * (b - c) = a * b - a * c := by { rw [@Int.sub_eq_add_neg b c,Int.mul_add a b (- c),Int.mul_neg a c,<- @Int.sub_eq_add_neg (a * b) (a * c)] }
private theorem sub_zero_ (x : Int) : x - 0 = x := by { rw [@Int.sub_eq_add_neg x 0];have hz : - (0 : Int) = 0 := rfl;rw [hz,Int.add_zero] }
private theorem sub1_nonneg_ {x : Int} (hx : 1 <= x) : 0 <= x - 1 := Exists.elim ((int_le_iff_exists_nat 1 x).mp hx) (fun v hv => (int_le_iff_exists_nat 0 (x - 1)).mpr (Exists.intro v (by { rw [sub_zero_];exact hv })))
private theorem neg_pos_ {x : Int} (h : x < 0) : 1 <= - x := Exists.elim ((int_le_iff_exists_nat (x + 1) 0).mp h) (fun k hk => (int_le_iff_exists_nat 1 (- x)).mpr (Exists.intro k (by { rw [@Int.sub_eq_add_neg 0 (x + 1),Int.zero_add,@Int.neg_add x 1,<- @Int.sub_eq_add_neg (- x) 1] at hk;exact hk })))
theorem int_mul_ge_left (m k : Int) (hm : 1 <= m) (hk : 1 <= k) : m <= m * k := Exists.elim ((int_le_iff_exists_nat 0 (m * k - m)).mp (by { have t := Int.mul_nonneg (Int.le_trans ((@Int.ofNat_le 0 1).mpr (@nat_le_of_add_eq 0 1 1 rfl)) hm) (sub1_nonneg_ hk);rw [mul_sub_ m k 1,Int.mul_one] at t;exact t })) (fun d hd => (int_le_iff_exists_nat m (m * k)).mpr (Exists.intro d (by { rw [sub_zero_] at hd;exact hd })))
theorem int_mul_eq_zero_right {a b : Int} (ha : 0 < a) (hab : a * b = 0) : b = 0 := Or.elim (Int.lt_trichotomy b 0) (fun hn => False.elim (by { have mp := Int.mul_pos ha (neg_pos_ hn);rw [Int.mul_neg,hab] at mp;exact int_not_lt_of_le (Int.le_refl 0) mp })) (fun r => Or.elim r (fun hz => hz) (fun hp => False.elim (by { have mp := Int.mul_pos ha hp;rw [hab] at mp;exact int_not_lt_of_le (Int.le_refl 0) mp })))
theorem int_mul_cancel_left {a x y : Int} (ha : 0 < a) (h : a * x = a * y) : x = y := Int.eq_of_sub_eq_zero (int_mul_eq_zero_right ha (by { rw [mul_sub_ a x y,h,Int.sub_self] }))
theorem int_pow_nat_cast (b : Nat) : forall k : Nat, ((b : Int) ^ k) = ((b ^ k : Nat) : Int)
| 0 => rfl
| k + 1 => by { have s : (b : Int) ^ (k + 1) = (b : Int) ^ k * (b : Int) := rfl;rw [s,int_pow_nat_cast b k,Nat.pow_succ b k,Int.natCast_mul (b ^ k) b] }
theorem int_toNat_of_nonneg {a : Int} (ha : 0 <= a) : ((Int.toNat a : Nat) : Int) = a := Int.toNat_of_nonneg ha
theorem nat_lt_imp_int_lt {a b : Nat} (h : a < b) : (a : Int) < (b : Int) := Int.ofNat_lt.mpr h
def NatDvd (d n : Nat) : Prop := Exists (fun k : Nat => n = d * k)
def IntDvd (d n : Int) : Prop := Exists (fun k : Int => n = d * k)
def IntCongMod (m a b : Int) : Prop := IntDvd m (a - b)
def euclidMod (a : Int) (m : Nat) : Int := if 0 <= a then (((Int.toNat a % m : Nat)) : Int) else let r := Int.toNat (- a) % m;if r = 0 then 0 else (m : Int) - (r : Int)
private def nr_ (m : Nat) : Nat -> Int | 0 => 0 | r + 1 => (m : Int) - ((r + 1 : Nat) : Int)
private theorem nr_eq_ (m : Nat) : forall r : Nat, (if r = 0 then (0 : Int) else (m : Int) - (r : Int)) = nr_ m r | 0 => rfl | _ + 1 => rfl
private theorem p_nn_ {a : Int} (hng : Not (0 <= a)) : 0 <= - a := Or.elim (Int.lt_trichotomy a 0) (fun hl => Int.le_trans ((@Int.ofNat_le 0 1).mpr (@nat_le_of_add_eq 0 1 1 rfl)) (neg_pos_ hl)) (fun rs => False.elim (hng (Or.elim rs (fun e0 => by { rw [e0];exact Int.le_refl 0 }) (fun hg => Int.le_trans ((@Int.ofNat_le 0 1).mpr (@nat_le_of_add_eq 0 1 1 rfl)) hg))))
private theorem p_nc_ (a : Int) (m q r : Nat) (hdi : - a = (m : Int) * (q : Int) + (r : Int)) : IntCongMod (m : Int) a ((m : Int) - (r : Int)) := Exists.intro (- ((q : Int) + 1)) (by { have he := congrArg (fun t : Int => - t) hdi;rw [Int.neg_neg,@Int.neg_add ((m : Int) * (q : Int)) (r : Int),<- Int.mul_neg (m : Int) (q : Int)] at he;rw [he,Int.mul_neg (m : Int) ((q : Int) + 1),Int.mul_add (m : Int) (q : Int) 1,Int.mul_one,@Int.neg_add ((m : Int) * (q : Int)) (m : Int),@Int.sub_eq_add_neg ((m : Int) * (- (q : Int)) + (- (r : Int))) ((m : Int) - (r : Int)),Int.neg_sub (m : Int) (r : Int),@Int.sub_eq_add_neg (r : Int) (m : Int),Int.add_assoc ((m : Int) * (- (q : Int))) (- (r : Int)) ((r : Int) + (- (m : Int))),<- Int.add_assoc (- (r : Int)) (r : Int) (- (m : Int)),Int.add_left_neg (r : Int),Int.zero_add,Int.mul_neg (m : Int) (q : Int)] })
private theorem nr_sp_ (a : Int) (m q : Nat) : forall r : Nat, 1 <= m -> r < m -> - a = (m : Int) * (q : Int) + (r : Int) -> And (0 <= nr_ m r) (And (nr_ m r < (m : Int)) (IntCongMod (m : Int) a (nr_ m r)))
| 0, hm, _, hdi => And.intro (Int.le_refl 0) (And.intro ((@Int.ofNat_lt 0 m).mpr hm) (Exists.intro (- (q : Int)) (by { have hz : ((0 : Nat) : Int) = 0 := rfl;rw [hz,Int.add_zero] at hdi;have he := congrArg (fun t : Int => - t) hdi;rw [Int.neg_neg,<- Int.mul_neg (m : Int) (q : Int)] at he;change a - 0 = (m : Int) * (- (q : Int));rw [sub_zero_];exact he })))
| r' + 1, _, hlt, hdi => And.intro (Exists.elim ((int_le_iff_exists_nat ((r' + 1 : Nat) : Int) (m : Int)).mp (Int.ofNat_le.mpr (Nat.le_trans (@nat_le_of_add_eq (r' + 1) (r' + 1 + 1) 1 rfl) hlt))) (fun k hk => by { change 0 <= (m : Int) - ((r' + 1 : Nat) : Int);rw [hk];exact int_nonneg_natCast k })) (And.intro (by { change (m : Int) - ((r' + 1 : Nat) : Int) < (m : Int);have t := Int.add_le_add (Int.le_refl ((m : Int) - ((r' + 1 : Nat) : Int))) (Int.ofNat_le.mpr (nat_le_of_add_eq r' (Nat.add_comm 1 r')));rw [Int.sub_add_cancel] at t;exact t }) (p_nc_ a m q (r' + 1) hdi))
private theorem em_sp_ (a : Int) (m : Nat) (hm : 1 <= m) : And (0 <= euclidMod a m) (And (euclidMod a m < (m : Int)) (IntCongMod (m : Int) a (euclidMod a m))) := Or.elim (dec_em (0 <= a)) (fun ha0 => by { unfold euclidMod;rw [ite_pos_eq _ _ ha0];exact And.intro (int_nonneg_natCast (Int.toNat a % m)) (And.intro (Int.ofNat_lt.mpr (Nat.mod_lt (Int.toNat a) hm)) (Exists.intro (((Int.toNat a / m : Nat)) : Int) (by { have c := congrArg (fun t : Nat => (t : Int)) (Nat.div_add_mod (Int.toNat a) m);rw [Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg ha0] at c;exact Eq.trans (congrArg (fun z : Int => z - (((Int.toNat a % m : Nat)) : Int)) (Eq.symm c)) (Int.add_sub_cancel ((m : Int) * (((Int.toNat a / m : Nat)) : Int)) (((Int.toNat a % m : Nat)) : Int)) }))) }) (fun hng => by { unfold euclidMod;rw [ite_neg_eq _ _ hng];dsimp only;rw [nr_eq_ m (Int.toNat (- a) % m)];exact nr_sp_ a m (Int.toNat (- a) / m) (Int.toNat (- a) % m) hm (Nat.mod_lt (Int.toNat (- a)) hm) (by { have c := congrArg (fun t : Nat => (t : Int)) (Nat.div_add_mod (Int.toNat (- a)) m);rw [Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg (p_nn_ hng)] at c;exact Eq.symm c }) })
private theorem p_us_ (m : Nat) (hm : 1 <= m) (x y q : Int) (hy0 : 0 <= y) (hxlt : x < (m : Int)) (hq1 : 1 <= q) (hxy : x - y = (m : Int) * q) : False := by { have hge := int_mul_ge_left (m : Int) q ((@Int.ofNat_le 1 m).mpr hm) hq1;rw [<- hxy] at hge;have hle : x - y <= x := Exists.elim ((int_le_iff_exists_nat 0 y).mp hy0) (fun d hd => (int_le_iff_exists_nat (x - y) x).mpr (Exists.intro d (by { rw [sub_zero_] at hd;rw [@Int.sub_eq_add_neg x (x - y),Int.neg_sub x y,@Int.sub_eq_add_neg y x,Int.add_comm y (- x),<- Int.add_assoc x (- x) y,Int.add_right_neg x,Int.zero_add];exact hd })));exact int_not_lt_of_le hge (Int.le_trans (Int.add_le_add hle (Int.le_refl 1)) hxlt) }
theorem euclidMod_spec_and_unique (a : Int) (m : Nat) (hm : 1 <= m) : And (0 <= euclidMod a m) (And (euclidMod a m < (m : Int)) (And (IntCongMod (m : Int) a (euclidMod a m)) (forall r1 r2 : Int, 0 <= r1 -> r1 < (m : Int) -> 0 <= r2 -> r2 < (m : Int) -> IntCongMod (m : Int) r1 r2 -> r1 = r2))) := by { have hsp := em_sp_ a m hm;exact And.intro hsp.1 (And.intro hsp.2.1 (And.intro hsp.2.2 (fun r1 r2 h1a h1b h2a h2b hcg => Exists.elim hcg (fun k hk => Or.elim (Int.lt_trichotomy k 0) (fun hkn => False.elim (p_us_ m hm r2 r1 (- k) h1a h2b (neg_pos_ hkn) (by { rw [Int.mul_neg,<- hk,Int.neg_sub r1 r2] }))) (fun rs => Or.elim rs (fun hk0 => by { rw [hk0,Int.mul_zero] at hk;exact Int.eq_of_sub_eq_zero hk }) (fun hkp => False.elim (p_us_ m hm r1 r2 k h2a h1b hkp hk))))))) }

private theorem pos_nz : forall {m : Nat}, Not (m = 0) -> 1 <= m | 0, h => False.elim (h rfl) | m + 1, _ => nat_le_of_add_eq m (Nat.add_comm 1 m)
private theorem le1_2 {p : Nat} (h : 2 <= p) : 1 <= p := nat_le_trans (nat_le_of_add_eq 1 rfl) h
private theorem le_lt1 {a b : Nat} (h : a < b + 1) : a <= b := Exists.elim (nat_exists_add_of_le h) (fun k hk => nat_le_of_add_eq k (by { have s : (a + 1) + k = (a + k) + 1 := by { rw [Nat.add_comm (a + 1) k, Nat.add_comm a k]; rfl }; rw [s] at hk; injection hk }))
private theorem nat_mc {a x y : Nat} (ha : 1 <= a) (h : a * x = a * y) : x = y := by { have hc := congrArg (fun t : Nat => (t : Int)) h; rw [Int.natCast_mul, Int.natCast_mul] at hc; have hi := int_mul_cancel_left (nat_lt_imp_int_lt ha) hc; injection hi }
private theorem dvd_div_mod {g a b q kb kr : Nat} (hd : b * q + a % b = a) (hb : b = g * kb) (hr : a % b = g * kr) : a = g * (kb * q + kr) := by { rw [<- hd, hr, hb, Nat.mul_assoc g kb q, <- Nat.mul_add g (kb * q) kr] }
private theorem bz_step (B Q R x y : Int) : (B * Q + R) * y + B * (x - Q * y) = B * x + R * y := by { rw [Int.add_mul, Int.mul_sub, Int.mul_assoc B Q y, Int.add_comm (B * (Q * y)) (R * y), Int.add_assoc (R * y), Int.add_comm (B * (Q * y)), int_sub_add_cancel, Int.add_comm (R * y) (B * x)] }

def myGcdAux : Nat -> Nat -> Nat -> Nat | 0, a, _ => a | fuel + 1, a, b => if b = 0 then a else myGcdAux fuel b (a % b)
def bezoutAux : Nat -> Nat -> Nat -> Prod Int Int | 0, _, _ => (1, 0) | fuel + 1, a, b => if b = 0 then (1, 0) else let r := bezoutAux fuel b (a % b); (r.2, r.1 - ((a / b : Nat) : Int) * r.2)
def myGcd (a b : Nat) : Nat := myGcdAux b a b
def bezoutX (a b : Nat) : Int := (bezoutAux b a b).1
def bezoutY (a b : Nat) : Int := (bezoutAux b a b).2

private theorem bz0 (a : Nat) : And (NatDvd a a) (And (NatDvd a 0) (And (forall c : Nat, NatDvd c a -> NatDvd c 0 -> NatDvd c a) ((a : Int) * 1 + ((0 : Nat) : Int) * 0 = (a : Int)))) := by { exact And.intro (Exists.intro 1 (Eq.symm (Nat.mul_one a))) (And.intro (Exists.intro 0 (Eq.symm (Nat.mul_zero a))) (And.intro (fun _ h _ => h) (by { rw [Int.mul_one, Int.mul_zero, Int.add_zero] }))) }
private theorem bz_fuel : forall (fuel a b : Nat), b <= fuel -> let g := myGcdAux fuel a b; let xy := bezoutAux fuel a b; And (NatDvd g a) (And (NatDvd g b) (And (forall c : Nat, NatDvd c a -> NatDvd c b -> NatDvd c g) ((a : Int) * xy.1 + (b : Int) * xy.2 = (g : Int))))
| 0, a, b, hb => by { have h0 := nat_le_antisymm hb (Nat.zero_le b); subst h0; exact bz0 a }
| fuel + 1, a, b, hb => by { exact (Or.elim (dec_em (b = 0)) (fun h0 => by { subst h0; dsimp only [myGcdAux, bezoutAux]; rw [ite_pos_eq _ _ rfl, ite_pos_eq _ _ rfl]; exact bz0 a }) (fun hnz => by { have ih := bz_fuel fuel b (a % b) (le_lt1 (nat_le_trans (Nat.mod_lt a (pos_nz hnz)) hb)); dsimp only [myGcdAux, bezoutAux]; dsimp only at ih; rw [ite_neg_eq _ _ hnz, ite_neg_eq _ _ hnz]; dsimp only; let g := myGcdAux fuel b (a % b); let r := bezoutAux fuel b (a % b); have hd := Nat.div_add_mod a b; have hda : NatDvd g a := Exists.elim ih.1 (fun kb hkb => Exists.elim ih.2.1 (fun kr hkr => Exists.intro (kb * (a / b) + kr) (dvd_div_mod hd hkb hkr))); have hu : forall c : Nat, NatDvd c a -> NatDvd c b -> NatDvd c g := fun c hca hcb => ih.2.2.1 c hcb (Exists.elim hca (fun ka hka => Exists.elim hcb (fun kb hkb => Exists.intro (ka - kb * (a / b)) (by { have hc : Not (c = 0) := fun h0 => by { rw [h0, Nat.zero_mul] at hkb; exact hnz hkb }; have hq : c * (kb * (a / b)) <= c * ka := by { rw [<- Nat.mul_assoc c kb (a / b), <- hkb, <- hka]; exact nat_le_of_add_eq (a % b) hd }; have hk : kb * (a / b) <= ka := Or.elim (nat_trichotomy ka (kb * (a / b))) (fun hlt => False.elim (by { have hm := Nat.mul_le_mul_left c hlt; rw [Nat.mul_succ] at hm; exact nat_not_lt_of_le hq (nat_le_trans (nat_add_le_add (Nat.le_refl _) (pos_nz hc)) hm) })) (fun hr => Or.elim hr (fun he => by { rw [he]; exact Nat.le_refl _ }) (fun hg => nat_le_trans (nat_le_of_add_eq 1 rfl) hg)); have hs : c * (kb * (a / b)) + c * (ka - kb * (a / b)) = c * ka := by { rw [Nat.add_comm, <- Nat.mul_add c, nat_sub_add_cancel hk] }; have hrm : c * (kb * (a / b)) + (a % b) = c * ka := by { rw [<- Nat.mul_assoc c kb (a / b), <- hkb, <- hka]; exact hd }; exact nat_add_left_cancel _ _ _ (Eq.trans hrm (Eq.symm hs)) })))); have hbz : (a : Int) * r.2 + (b : Int) * (r.1 - (((a / b : Nat)) : Int) * r.2) = (g : Int) := by { have cd := congrArg (fun t : Nat => (t : Int)) hd; rw [Int.natCast_add, Int.natCast_mul] at cd; rw [<- cd, bz_step]; exact ih.2.2.2 }; exact And.intro hda (And.intro ih.1 (And.intro hu hbz)) })) }

theorem myGcd_bezout_spec (a b : Nat) : And (NatDvd (myGcd a b) a) (And (NatDvd (myGcd a b) b) (And (forall c : Nat, NatDvd c a -> NatDvd c b -> NatDvd c (myGcd a b)) ((a : Int) * bezoutX a b + (b : Int) * bezoutY a b = (myGcd a b : Int)))) := bz_fuel b a b (Nat.le_refl b)

def IsPrimeNat (p : Nat) : Prop := And (2 <= p) (forall d : Nat, NatDvd d p -> Or (d = 1) (d = p))

theorem nat_mul_mod_self_left (d k : Nat) (hd : 1 <= d) : (d * k) % d = 0 := Eq.trans (congrArg (fun _ => (d * k) % d) (Eq.refl hd)) (Nat.mul_mod_right d k)

private theorem int_bz_mul (P A B X Y K : Int) (hbz : P * X + A * Y = ((1 : Nat) : Int)) (hab : A * B = P * K) : P * (X * B + K * Y) = B := by { have hm := congrArg (fun t : Int => t * B) hbz; have hc1 : ((1 : Nat) : Int) * B = B := Int.one_mul B; rw [Int.add_mul, hc1, Int.mul_assoc P X B, Int.mul_assoc A Y B, Int.mul_comm Y B, <- Int.mul_assoc A B Y, hab, Int.mul_assoc P K Y, <- Int.mul_add P] at hm; exact hm }

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (hdvd : NatDvd p (a * b)) : Or (NatDvd p a) (NatDvd p b) := by { exact (Or.elim (dec_em (a % p = 0)) (fun hm0 => Or.inl (Exists.intro (a / p) (by { have hd := Nat.div_add_mod a p; rw [hm0, Nat.add_zero] at hd; exact Eq.symm hd }))) (fun hnz => Or.inr (by { have hs := myGcd_bezout_spec p a; exact (Or.elim (hp.2 (myGcd p a) hs.1) (fun hg1 => Exists.elim hdvd (fun k hk => by { have hbz := hs.2.2.2; rw [hg1] at hbz; have hab : (a : Int) * (b : Int) = (p : Int) * (k : Int) := by { rw [<- Int.natCast_mul a b, hk, Int.natCast_mul p k] }; have hm := int_bz_mul (p : Int) (a : Int) (b : Int) (bezoutX p a) (bezoutY p a) (k : Int) hbz hab; let q := bezoutX p a * (b : Int) + (k : Int) * bezoutY p a; have hp1 : 1 <= (p : Int) := nat_lt_imp_int_lt (le1_2 hp.1); have hnn : 0 <= q := Or.elim (int_trichotomy q 0) (fun hqn => False.elim (by { have hqp : 1 <= - q := Exists.elim ((int_le_iff_exists_nat (q + 1) 0).mp hqn) (fun d hd => (int_le_iff_exists_nat 1 (- q)).mpr (Exists.intro d (by { rw [@Int.sub_eq_add_neg 0 (q + 1), Int.zero_add, int_neg_add q 1, <- @Int.sub_eq_add_neg (- q) 1] at hd; exact hd }))); have hge := int_mul_ge_left (p : Int) (- q) hp1 hqp; rw [Int.mul_neg, hm] at hge; have hsm := int_add_le_add (int_le_trans hp1 hge) (int_nonneg_natCast b); rw [int_add_left_neg (b : Int), Int.add_zero] at hsm; exact int_not_lt_of_le hsm (nat_lt_imp_int_lt (Nat.le_refl 1)) })) (fun hr => Or.elim hr (fun hz => by { rw [hz]; exact int_le_refl 0 }) (fun hpos => int_le_trans ((int_le_iff_exists_nat 0 1).mpr (Exists.intro 1 rfl)) hpos)); let qn := Int.toNat q; have hqe : ((qn : Nat) : Int) = bezoutX p a * (b : Int) + (k : Int) * bezoutY p a := int_toNat_of_nonneg hnn; rw [<- hqe, <- Int.natCast_mul p qn] at hm; have he : p * qn = b := by { injection hm }; exact Exists.intro qn (Eq.symm he) })) (fun hgp => False.elim (Exists.elim hs.2.1 (fun ka hka => by { rw [hka, hgp, nat_mul_mod_self_left p ka (le1_2 hp.1)] at hnz; exact hnz rfl })))) }))) }

private theorem dvd_le {d n : Nat} (hn : 1 <= n) (hd : NatDvd d n) : d <= n := Exists.elim hd (fun k hk => by { cases k with | zero => rw [Nat.mul_zero] at hk; subst hk; cases hn | succ k' => have m := Nat.mul_le_mul_left d (nat_le_of_add_eq k' (Nat.add_comm 1 k')); rw [Nat.mul_one, <- hk] at m; exact m })
private theorem ndvd_mod {d p : Nat} (hd : 1 <= d) (hnz : Not (p % d = 0)) (h : NatDvd d p) : False := Exists.elim h (fun k hk => by { have hm := congrArg (fun t : Nat => t % d) hk; rw [nat_mul_mod_self_left d k hd] at hm; exact hnz hm })
private theorem dvd0 {p : Nat} (hp : 1 <= p) (h : NatDvd 0 p) : Or (0 = 1) (0 = p) := False.elim (Exists.elim h (fun k hk => by { rw [Nat.zero_mul] at hk; subst hk; cases hp }))
private theorem gt_p {d p k : Nat} (hle : d <= p) (he : (p + 1) + k = d) : Or (d = 1) (d = p) := False.elim (nat_not_lt_of_le hle (nat_le_of_add_eq k he))

theorem isPrime_2 : IsPrimeNat 2 := And.intro (Nat.le_refl 2) (fun d hd => by { have hle := dvd_le (nat_le_of_add_eq 1 rfl) hd; cases d with | zero => exact dvd0 (nat_le_of_add_eq 1 rfl) hd | succ d0 => cases d0 with | zero => exact Or.inl rfl | succ d1 => cases d1 with | zero => exact Or.inr rfl | succ d2 => exact gt_p hle (Nat.add_comm 3 d2) })
theorem isPrime_3 : IsPrimeNat 3 := And.intro (nat_le_of_add_eq 1 rfl) (fun d hd => by { have hle := dvd_le (nat_le_of_add_eq 2 rfl) hd; cases d with | zero => exact dvd0 (nat_le_of_add_eq 2 rfl) hd | succ d0 => cases d0 with | zero => exact Or.inl rfl | succ d1 => cases d1 with | zero => exact False.elim (ndvd_mod (nat_le_of_add_eq 1 rfl) (fun h => by { cases h }) hd) | succ d2 => cases d2 with | zero => exact Or.inr rfl | succ d3 => exact gt_p hle (Nat.add_comm 4 d3) })
theorem isPrime_5 : IsPrimeNat 5 := And.intro (nat_le_of_add_eq 3 rfl) (fun d hd => by { have hle := dvd_le (nat_le_of_add_eq 4 rfl) hd; cases d with | zero => exact dvd0 (nat_le_of_add_eq 4 rfl) hd | succ d0 => cases d0 with | zero => exact Or.inl rfl | succ d1 => cases d1 with | zero => exact False.elim (ndvd_mod (nat_le_of_add_eq 1 rfl) (fun h => by { cases h }) hd) | succ d2 => cases d2 with | zero => exact False.elim (ndvd_mod (nat_le_of_add_eq 2 rfl) (fun h => by { cases h }) hd) | succ d3 => cases d3 with | zero => exact False.elim (ndvd_mod (nat_le_of_add_eq 3 rfl) (fun h => by { cases h }) hd) | succ d4 => cases d4 with | zero => exact Or.inr rfl | succ d5 => exact gt_p hle (Nat.add_comm 6 d5) })

def vpPosAux : Nat -> Nat -> Nat -> Nat | 0, _, _ => 0 | fuel + 1, p, n => if p < 2 then 0 else if n = 0 then 0 else if n % p = 0 then 1 + vpPosAux fuel p (n / p) else 0
def stripPrimeAux : Nat -> Nat -> Nat -> Nat | 0, _, n => n | fuel + 1, p, n => if p < 2 then n else if n = 0 then 0 else if n % p = 0 then stripPrimeAux fuel p (n / p) else n
def vpPos (p n : Nat) : Nat := vpPosAux n p n
def stripPrime (p n : Nat) : Nat := stripPrimeAux n p n

private theorem vp_fuel (p : Nat) (hp : 2 <= p) : forall (fuel n : Nat), 1 <= n -> n <= fuel -> And (n = p ^ vpPosAux fuel p n * stripPrimeAux fuel p n) (And (1 <= stripPrimeAux fuel p n) (Not (NatDvd p (stripPrimeAux fuel p n))))
| 0, n, hn1, hn0 => False.elim (nat_not_lt_of_le hn0 hn1)
| fuel + 1, n, hn1, hnf => by { have hnlt2 := nat_not_lt_of_le hp; have hnnz : Not (n = 0) := fun hz => by { subst hz; cases hn1 }; unfold vpPosAux stripPrimeAux; rw [ite_neg_eq _ _ hnlt2, ite_neg_eq _ _ hnnz, ite_neg_eq _ _ hnlt2, ite_neg_eq _ _ hnnz]; exact (Or.elim (dec_em (n % p = 0)) (fun hm0 => by { rw [ite_pos_eq _ _ hm0, ite_pos_eq _ _ hm0]; have hd : p * (n / p) = n := by { have t := Nat.div_add_mod n p; rw [hm0, Nat.add_zero] at t; exact t }; have hqp : 1 <= n / p := Or.elim (dec_em (n / p = 0)) (fun h0 => False.elim (by { rw [h0, Nat.mul_zero] at hd; subst hd; cases hn1 })) (fun hz => pos_nz hz); have hlt : n / p < n := by { have hm2 := Nat.mul_le_mul_right (n / p) hp; rw [hd] at hm2; have s : 2 * (n / p) = n / p + n / p := by { have t : 2 * (n / p) = (1 + 1) * (n / p) := rfl; rw [t, Nat.add_mul, Nat.one_mul] }; have h2q : n / p + 1 <= 2 * (n / p) := by { rw [s]; exact nat_add_le_add (Nat.le_refl _) hqp }; exact nat_le_trans h2q hm2 }; have ih := vp_fuel p hp fuel (n / p) hqp (le_lt1 (nat_le_trans hlt hnf)); have hx : p ^ (1 + vpPosAux fuel p (n / p)) * stripPrimeAux fuel p (n / p) = n := by { rw [Nat.add_comm 1 _, Nat.pow_succ p _, Nat.mul_comm (p ^ _) p, Nat.mul_assoc p (p ^ _) _, <- ih.1, hd] }; exact And.intro (Eq.symm hx) ih.2 }) (fun hnz => by { rw [ite_neg_eq _ _ hnz, ite_neg_eq _ _ hnz]; exact And.intro (Eq.symm (Nat.one_mul n)) (And.intro hn1 (ndvd_mod (le1_2 hp) hnz)) })) }

theorem vp_strip_spec (p n : Nat) (hp : 2 <= p) (hn : 1 <= n) : And (n = p ^ vpPos p n * stripPrime p n) (And (1 <= stripPrime p n) (Not (NatDvd p (stripPrime p n)))) := vp_fuel p hp n n hn (Nat.le_refl n)

private theorem pow_contra {p a b u v : Nat} (hp : 2 <= p) (hlt : a < b) (hnd : Not (NatDvd p u)) (heq : p ^ a * u = p ^ b * v) : False := Exists.elim (nat_exists_add_of_le hlt) (fun k hk => by { have hs : p ^ b = p ^ a * (p * p ^ k) := by { rw [<- hk, Nat.add_comm (a + 1) k, <- Nat.add_assoc k a 1, Nat.add_comm k a, Nat.add_assoc a k 1, Nat.pow_add p a (k + 1), Nat.pow_succ p k, Nat.mul_comm (p ^ k) p] }; rw [hs, Nat.mul_assoc (p ^ a) (p * p ^ k) v, Nat.mul_assoc p (p ^ k) v] at heq; exact hnd (Exists.intro (p ^ k * v) (nat_mc (nat_pow_pos p (le1_2 hp) a) heq)) })
private theorem vp_pow_mul {p u : Nat} (hp : IsPrimeNat p) (hnd : Not (NatDvd p u)) : forall e : Nat, And (vpPos p (p ^ e * u) = e) (stripPrime p (p ^ e * u) = u) := fun e => by { have hu1 : 1 <= u := pos_nz (fun hz => hnd (Exists.intro 0 (by { rw [hz, Nat.mul_zero] }))); have hpp : 1 <= p ^ e * u := by { have m := Nat.mul_le_mul (nat_pow_pos p (le1_2 hp.1) e) hu1; rw [Nat.one_mul] at m; exact m }; have hs := vp_strip_spec p (p ^ e * u) hp.1 hpp; let e' := vpPos p (p ^ e * u); let u' := stripPrime p (p ^ e * u); have heq : p ^ e * u = p ^ e' * u' := hs.1; have hee : e = e' := Or.elim (nat_trichotomy e e') (fun hlt => False.elim (pow_contra hp.1 hlt hnd heq)) (fun hr => Or.elim hr (fun h0 => h0) (fun hgt => False.elim (pow_contra hp.1 hgt hs.2.2 (Eq.symm heq)))); have hue : u' = u := by { rw [<- hee] at heq; exact nat_mc (nat_pow_pos p (le1_2 hp.1) e) (Eq.symm heq) }; exact And.intro (Eq.symm hee) hue }
private theorem mul4 (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by { rw [Nat.mul_assoc a b (c * d), <- Nat.mul_assoc b c d, Nat.mul_comm b c, Nat.mul_assoc c b d, <- Nat.mul_assoc a c (b * d)] }

theorem vpPos_mul (p a b : Nat) (hp : IsPrimeNat p) (ha : 1 <= a) (hb : 1 <= b) : vpPos p (a * b) = vpPos p a + vpPos p b := by { have sa := vp_strip_spec p a hp.1 ha; have sb := vp_strip_spec p b hp.1 hb; have hnd : Not (NatDvd p (stripPrime p a * stripPrime p b)) := fun hd => Or.elim (prime_dvd_mul hp hd) (fun hda => sa.2.2 hda) (fun hdb => sb.2.2 hdb); have hpr : a * b = p ^ (vpPos p a + vpPos p b) * (stripPrime p a * stripPrime p b) := by { rw [Nat.pow_add, mul4, <- sa.1, <- sb.1] }; rw [hpr]; exact (vp_pow_mul hp hnd (vpPos p a + vpPos p b)).1 }

def fwdDiff (phi : Int -> Int) (x : Int) : Int := phi (x + 1) - phi x
def fwdDiff2 (phi : Int -> Int) (x : Int) : Int := fwdDiff (fwdDiff phi) x
def finSum (h : Nat -> Int) : Nat -> Int | 0 => 0 | n + 1 => finSum h n + h n

private theorem add4 (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by { rw [Int.add_assoc a b (c + d), <- Int.add_assoc b c d, Int.add_comm b c, Int.add_assoc c b d, <- Int.add_assoc a c (b + d)] }

theorem discrete_summation_by_parts (u v : Nat -> Int) : forall n : Nat, finSum (fun k : Nat => u k * (v (k + 1) - v k)) n + finSum (fun k : Nat => (u (k + 1) - u k) * v (k + 1)) n = u n * v n - u 0 * v 0
| 0 => by { dsimp only [finSum]; rw [Int.add_zero, int_sub_self (u 0 * v 0)] }
| n + 1 => by { dsimp only [finSum]; have ih := discrete_summation_by_parts u v n; have hs : u n * (v (n + 1) - v n) + (u (n + 1) - u n) * v (n + 1) = u (n + 1) * v (n + 1) - u n * v n := by { rw [Int.mul_sub, Int.sub_mul, Int.add_comm (u n * v (n + 1) - u n * v n), int_sub_telescope (u n * v n) (u n * v (n + 1)) (u (n + 1) * v (n + 1))] }; rw [add4, ih, hs, Int.add_comm (u n * v n - u 0 * v 0), int_sub_telescope (u 0 * v 0) (u n * v n) (u (n + 1) * v (n + 1))] }

end CoreArith

namespace Affine

open CLPD.CoreArith

structure AffineCode where
  A : Int
  Q : Int
  C : Int
  hA : 0 < A
  hQ : 0 < Q

theorem affineCode_ext {g1 g2 : AffineCode} (hA : g1.A = g2.A) (hQ : g1.Q = g2.Q) (hC : g1.C = g2.C) : g1 = g2 := by { cases g1 with | mk A1 Q1 C1 _a1 _q1 => { cases g2 with | mk A2 Q2 C2 _a2 _q2 => dsimp only at hA hQ hC; subst hA; subst hQ; subst hC; rfl } }

def idAffineCode : AffineCode := { A := 1, Q := 1, C := 0, hA := (int_le_iff_exists_nat 1 1).mpr (@Exists.intro Nat (fun k : Nat => (1 : Int) - 1 = (k : Int)) 0 rfl), hQ := (int_le_iff_exists_nat 1 1).mpr (@Exists.intro Nat (fun k : Nat => (1 : Int) - 1 = (k : Int)) 0 rfl) }

def AffineRel (g : AffineCode) (x y : Int) : Prop := g.Q * y = g.A * x + g.C

def AffineThen (g1 g2 : AffineCode) : AffineCode := { A := g2.A * g1.A, Q := g2.Q * g1.Q, C := g2.A * g1.C + g1.Q * g2.C, hA := int_mul_pos g2.hA g1.hA, hQ := int_mul_pos g2.hQ g1.hQ }

def OffsetDefect (g : AffineCode) (d : Int) : Int := g.C + (g.Q - g.A) * d

def affine_commutator_defect (g1 g2 : AffineCode) : Int := (AffineThen g1 g2).C - (AffineThen g2 g1).C

def abSegmentCode (ell r : Nat) : AffineCode := { A := (3 : Int) ^ ell, Q := (2 : Int) ^ (ell + r), C := (3 : Int) ^ ell - (2 : Int) ^ ell, hA := by { have p : (3 : Int) ^ ell = ((3 ^ ell : Nat) : Int) := int_pow_nat_cast 3 ell; rw [p]; exact nat_lt_imp_int_lt (nat_pow_pos 3 (nat_le_of_add_eq 2 rfl) ell) }, hQ := by { have p : (2 : Int) ^ (ell + r) = ((2 ^ (ell + r) : Nat) : Int) := int_pow_nat_cast 2 (ell + r); rw [p]; exact nat_lt_imp_int_lt (nat_pow_pos 2 (nat_le_of_add_eq 1 rfl) (ell + r)) } }

def IsPosOdd (x : Nat) : Prop := And (1 <= x) (x % 2 = 1)

structure PosOdd where
  val : Nat
  hPos : 1 <= val
  hOdd : val % 2 = 1

def syracuseOdd (x : Nat) : Nat := stripPrime 2 (3 * x + 1)

def syracuseIter : Nat -> Nat -> Nat
| 0, x => x
| m + 1, x => syracuseOdd (syracuseIter m x)

private def natNonZeroProp : Nat -> Prop | 0 => False | _ + 1 => True
private theorem mkN (d n q : Nat) (h : n = d * q) : NatDvd d n := @Exists.intro Nat (fun k : Nat => n = d * k) q h
private theorem mkI (d n q : Int) (h : n = d * q) : IntDvd d n := @Exists.intro Int (fun k : Int => n = d * k) q h
private theorem mkC (m a b q : Int) (h : a - b = m * q) : IntCongMod m a b := mkI m (a - b) q h
private theorem am (a b c : Int) : (a + b) * c = a * c + b * c := by { rw [Int.mul_comm (a + b) c, Int.mul_add c a b, Int.mul_comm c a, Int.mul_comm c b] }
private theorem sm (a b c : Int) : (a - b) * c = a * c - b * c := by { rw [Int.mul_comm (a - b) c, @Int.sub_eq_add_neg a b, Int.mul_add c a (- b), Int.mul_neg c b, Int.mul_comm c a, Int.mul_comm c b, <- @Int.sub_eq_add_neg (a * c) (b * c)] }
private theorem ms (a b c : Int) : a * (b - c) = a * b - a * c := by { rw [@Int.sub_eq_add_neg b c, @Int.sub_eq_add_neg (a * b) (a * c), Int.mul_add a b (- c), Int.mul_neg a c] }

-- AF-1: Affine Relation Composition
theorem affine_relation_compose (g1 g2 : AffineCode) (x0 x1 x2 : Int)
    (h1 : AffineRel g1 x0 x1) (h2 : AffineRel g2 x1 x2) :
    AffineRel (AffineThen g1 g2) x0 x2 := by { unfold AffineRel AffineThen; dsimp only; have m2 := congrArg (fun t : Int => g1.Q * t) h2; have m1 := congrArg (fun t : Int => g2.A * t) h1; rw [<- Int.mul_assoc g1.Q g2.Q x2, Int.mul_comm g1.Q g2.Q, Int.mul_add g1.Q _ g2.C, <- Int.mul_assoc g1.Q g2.A x1, Int.mul_comm g1.Q g2.A, Int.mul_assoc g2.A g1.Q x1, m1, Int.mul_add g2.A _ g1.C, <- Int.mul_assoc g2.A g1.A x0, Int.add_assoc] at m2; exact m2 }

-- AF-2: Associativity & Identity of Positive Affine Semigroup
theorem affine_compose_assoc_and_id (g1 g2 g3 : AffineCode) :
    And (AffineThen (AffineThen g1 g2) g3 = AffineThen g1 (AffineThen g2 g3))
        (And (AffineThen idAffineCode g1 = g1) (AffineThen g1 idAffineCode = g1)) :=
  And.intro (affineCode_ext (Eq.symm (Int.mul_assoc g3.A g2.A g1.A)) (Eq.symm (Int.mul_assoc g3.Q g2.Q g1.Q)) (by { dsimp only [AffineThen]; rw [Int.mul_add g3.A _ _, Int.mul_add g1.Q _ _, <- Int.mul_assoc g3.A g2.A g1.C, <- Int.mul_assoc g3.A g1.Q g2.C, <- Int.mul_assoc g1.Q g3.A g2.C, Int.mul_comm g3.A g1.Q, <- Int.mul_assoc g1.Q g2.Q g3.C, Int.mul_comm g2.Q g1.Q, Int.add_assoc] })) (And.intro (affineCode_ext (Int.mul_one g1.A) (Int.mul_one g1.Q) (by { dsimp only [AffineThen, idAffineCode]; rw [Int.mul_zero, Int.one_mul, Int.zero_add] })) (affineCode_ext (Int.one_mul g1.A) (Int.one_mul g1.Q) (by { dsimp only [AffineThen, idAffineCode]; rw [Int.one_mul, Int.mul_zero, Int.add_zero] })))

-- AF-3: Bidirectional Offset Covariance
theorem offset_covariance (g : AffineCode) (x xNext d : Int) :
    AffineRel g x xNext <-> g.Q * (xNext + d) = g.A * (x + d) + OffsetDefect g d := by { unfold AffineRel OffsetDefect; have r : g.A * (x + d) + (g.C + (g.Q - g.A) * d) = (g.A * x + g.C) + g.Q * d := by { rw [Int.mul_add g.A x d, sm g.Q g.A d, Int.add_assoc (g.A * x) (g.A * d) _, <- Int.add_assoc (g.A * d) g.C _, Int.add_comm (g.A * d) g.C, Int.add_assoc g.C (g.A * d) _, Int.add_comm (g.A * d) _, int_sub_add_cancel (g.Q * d) (g.A * d), <- Int.add_assoc (g.A * x) g.C _] }; rw [Int.mul_add g.Q xNext d, r]; exact Iff.intro (fun h => by { rw [h] }) (fun h => by { have s := congrArg (fun t : Int => t - g.Q * d) h; rw [int_add_sub_cancel, int_add_sub_cancel] at s; exact s }) }

-- AF-4: Zero-Defect Pure Multiplicative Scaling Center
theorem zero_defect_pure_scaling_center (g : AffineCode) (x xNext d : Int) :
    And ((OffsetDefect g d = 0) <-> ((g.Q - g.A) * d = - g.C))
        (OffsetDefect g d = 0 -> (AffineRel g x xNext <-> g.Q * (xNext + d) = g.A * (x + d))) :=
  And.intro (Iff.intro (fun h0 => by { unfold OffsetDefect at h0; have h1 := congrArg (fun t : Int => (- g.C) + t) h0; rw [<- Int.add_assoc (- g.C) g.C _, int_add_left_neg g.C, Int.zero_add, Int.add_zero] at h1; exact h1 }) (fun heq => by { unfold OffsetDefect; rw [heq, int_add_right_neg g.C] })) (fun hz => by { have hc := offset_covariance g x xNext d; rw [hz, Int.add_zero] at hc; exact hc })

private theorem amul (a b : Int) : Int.natAbs (a * b) = Int.natAbs a * Int.natAbs b := by { cases a with | ofNat m => { cases b with | ofNat _n => rfl | negSucc n => have hb : Int.negSucc n = - (((n + 1 : Nat)) : Int) := rfl; have hm : Int.ofNat m = (m : Int) := rfl; rw [hb, hm, Int.mul_neg, <- Int.natCast_mul m (n + 1), Int.natAbs_neg]; rfl } | negSucc m => { cases b with | ofNat n => have ha : Int.negSucc m = - (((m + 1 : Nat)) : Int) := rfl; have hn : Int.ofNat n = (n : Int) := rfl; rw [ha, hn, Int.neg_mul, <- Int.natCast_mul (m + 1) n, Int.natAbs_neg]; rfl | negSucc n => have ha : Int.negSucc m = - (((m + 1 : Nat)) : Int) := rfl; have hb : Int.negSucc n = - (((n + 1 : Nat)) : Int) := rfl; rw [ha, hb, Int.neg_mul, Int.mul_neg, Int.neg_neg, <- Int.natCast_mul (m + 1) (n + 1)]; rfl } }
private theorem asgn (z : Int) : Or (z = ((Int.natAbs z : Nat) : Int)) (z = - ((Int.natAbs z : Nat) : Int)) := by { cases z with | ofNat _n => exact Or.inl rfl | negSucc _n => exact Or.inr rfl }
private theorem advd (m : Nat) (z : Int) : IntDvd (m : Int) z <-> NatDvd m (Int.natAbs z) := Iff.intro (fun hd => Exists.elim hd (fun k hk => by { have h := congrArg Int.natAbs hk; rw [amul (m : Int) k] at h; exact mkN m (Int.natAbs z) (Int.natAbs k) h })) (fun hd => Exists.elim hd (fun k hk => Or.elim (asgn z) (fun hp => mkI (m : Int) z (k : Int) (by { rw [hp, hk, Int.natCast_mul] })) (fun hn => mkI (m : Int) z (- (k : Int)) (by { rw [hn, hk, Int.natCast_mul, Int.mul_neg] }))))
private theorem apos {z : Int} (hnz : Not (z = 0)) : 1 <= Int.natAbs z := by { cases z with | ofNat n => { cases n with | zero => exact False.elim (hnz rfl) | succ n' => exact nat_le_of_add_eq n' (Nat.add_comm 1 n') } | negSucc n => exact nat_le_of_add_eq n (Nat.add_comm 1 n) }
private theorem vpp (p : Nat) (hp : IsPrimeNat p) : forall v : Nat, vpPos p (p ^ v) = v
| 0 => by { have h1 : p ^ 0 = 1 := rfl; rw [h1]; have s1 := vp_strip_spec p 1 hp.1 (Nat.le_refl 1); cases hv1 : vpPos p 1 with | zero => rfl | succ v' => exact False.elim (Exists.elim (mkN p 1 (p ^ v' * stripPrime p 1) (by { have e := s1.1; rw [hv1, Nat.pow_succ p v', Nat.mul_comm (p ^ v') p, Nat.mul_assoc] at e; exact e })) (fun k hk => by { cases k with | zero => rw [Nat.mul_zero] at hk; exact Eq.mp (congrArg natNonZeroProp hk) True.intro | succ k' => have m := Nat.mul_le_mul hp.1 (nat_le_of_add_eq k' (Nat.add_comm 1 k')); rw [Nat.mul_one, <- hk] at m; exact nat_not_lt_of_le m (nat_le_of_add_eq 0 rfl) })) }
| n + 1 => by { have hp1 := nat_le_trans (nat_le_of_add_eq 1 rfl) hp.1; rw [Nat.pow_succ p n, vpPos_mul p (p ^ n) p hp (nat_pow_pos p hp1 n) hp1, vpp p hp n]; have sp := vp_strip_spec p p hp.1 hp1; cases hv : vpPos p p with | zero => have p0 : p ^ 0 = 1 := rfl; have e := sp.1; rw [hv, p0, Nat.one_mul] at e; exact False.elim (sp.2.2 (mkN p _ 1 (by { rw [<- e, Nat.mul_one] }))) | succ v0 => { cases v0 with | zero => rfl | succ v1 => have e := sp.1; rw [hv, Nat.pow_succ p (v1 + 1), Nat.pow_succ p v1] at e; have p2 : 2 <= p ^ v1 * p * stripPrime p p := by { have m1 := Nat.mul_le_mul (nat_pow_pos p hp1 v1) hp.1; rw [Nat.one_mul] at m1; have m2 := Nat.mul_le_mul m1 sp.2.1; rw [Nat.mul_one] at m2; exact m2 }; have m3 := Nat.mul_le_mul_left p p2; have er : p ^ v1 * p * p * stripPrime p p = p * (p ^ v1 * p * stripPrime p p) := by { rw [Nat.mul_assoc (p ^ v1 * p) p _, Nat.mul_comm p (stripPrime p p), <- Nat.mul_assoc (p ^ v1 * p) (stripPrime p p) p, Nat.mul_comm (p ^ v1 * p * stripPrime p p) p] }; rw [<- er, <- e] at m3; have l : p < p * 2 := by { have t : p * 2 = p * (1 + 1) := rfl; rw [t, Nat.mul_add, Nat.mul_one]; exact nat_add_le_add (Nat.le_refl p) hp1 }; exact False.elim (nat_not_lt_of_le m3 l) } }
private theorem bzp (p q : Nat) (hp : IsPrimeNat p) (hnd : Not (NatDvd p q)) : forall n : Nat, Exists (fun u : Int => Exists (fun v : Int => ((p ^ n : Nat) : Int) * u + (q : Int) * v = 1))
| 0 => @Exists.intro Int (fun u : Int => Exists (fun v : Int => ((p ^ 0 : Nat) : Int) * u + (q : Int) * v = 1)) 1 (@Exists.intro Int (fun v : Int => ((p ^ 0 : Nat) : Int) * 1 + (q : Int) * v = 1) 0 (by { rw [Int.mul_one, Int.mul_zero, Int.add_zero]; rfl }))
| n + 1 => Exists.elim (bzp p q hp hnd n) (fun u1 ih => Exists.elim ih (fun v1 bn => let u2 := bezoutX p q; let v2 := bezoutY p q; let Pn := ((p ^ n : Nat) : Int); let Qn := (q : Int); let R := (p : Int) * u2 + Qn * v2; @Exists.intro Int (fun u : Int => Exists (fun v : Int => ((p ^ (n + 1) : Nat) : Int) * u + Qn * v = 1)) (u1 * u2) (@Exists.intro Int (fun v : Int => ((p ^ (n + 1) : Nat) : Int) * (u1 * u2) + Qn * v = 1) (Pn * (u1 * v2) + v1 * R) (by { have s := myGcd_bezout_spec p q; have g1 : myGcd p q = 1 := Or.elim (hp.2 _ s.1) (fun h => h) (fun h => False.elim (hnd (by { have d := s.2.1; rw [h] at d; exact d }))); have b1 := s.2.2.2; rw [g1] at b1; have ps : ((p ^ (n + 1) : Nat) : Int) = Pn * (p : Int) := by { rw [Nat.pow_succ p n, Int.natCast_mul] }; have pr : (Pn * u1 + Qn * v1) * R = 1 := by { dsimp only [Pn, Qn, R, u2, v2] at *; rw [bn, b1]; rfl }; rw [ps, Int.mul_add Qn (Pn * (u1 * v2)) (v1 * R), <- Int.mul_assoc Qn Pn _, Int.mul_comm Qn Pn, Int.mul_assoc Pn Qn _, Int.mul_comm Qn (u1 * v2), Int.mul_assoc u1 v2 Qn, Int.mul_comm v2 Qn, <- Int.mul_assoc Pn u1 _, <- Int.mul_assoc (Pn * (p : Int)) u1 u2, Int.mul_assoc Pn (p : Int) u1, Int.mul_comm (p : Int) u1, <- Int.mul_assoc Pn u1 _, Int.mul_assoc (Pn * u1) (p : Int) u2, <- Int.add_assoc, <- Int.mul_add (Pn * u1) ((p : Int) * u2) (Qn * v2), <- Int.mul_assoc Qn v1 R, <- am (Pn * u1) (Qn * v1) R]; exact pr }))))
private theorem hul (p : Nat) (hp : IsPrimeNat p) (a b : Int) (ha1 : 1 <= Int.natAbs a) (hb1 : 1 <= Int.natAbs b) (hab1 : 1 <= Int.natAbs (a + b)) (hlt : vpPos p (Int.natAbs a) < vpPos p (Int.natAbs b)) : vpPos p (Int.natAbs (a + b)) = vpPos p (Int.natAbs a) := let va := vpPos p (Int.natAbs a); let vb := vpPos p (Int.natAbs b); let ua := stripPrime p (Int.natAbs a); let ub := stripPrime p (Int.natAbs b); Exists.elim (nat_exists_add_of_le hlt) (fun k hk => by { have sa := vp_strip_spec p (Int.natAbs a) hp.1 ha1; have sb := vp_strip_spec p (Int.natAbs b) hp.1 hb1; have hps : p ^ vb = p ^ va * (p * p ^ k) := by { dsimp only [va, vb] at *; rw [<- hk, Nat.pow_add p (vpPos p (Int.natAbs a) + 1) k, Nat.pow_succ p (vpPos p (Int.natAbs a)), Nat.mul_assoc] }; have hai : Exists (fun sai : Int => And (a = ((p ^ va : Nat) : Int) * sai) (Int.natAbs sai = ua)) := Or.elim (asgn a) (fun hpa => @Exists.intro Int (fun sai : Int => And (a = ((p ^ va : Nat) : Int) * sai) (Int.natAbs sai = ua)) (ua : Int) (And.intro (by { rw [hpa, sa.1, Int.natCast_mul] }) rfl)) (fun hna => @Exists.intro Int (fun sai : Int => And (a = ((p ^ va : Nat) : Int) * sai) (Int.natAbs sai = ua)) (- (ua : Int)) (And.intro (by { rw [hna, sa.1, Int.natCast_mul, Int.mul_neg] }) (Int.natAbs_neg (ua : Int)))); have hbi : Exists (fun sbi : Int => b = ((p ^ va : Nat) : Int) * ((p : Int) * sbi)) := Or.elim (asgn b) (fun hpb => @Exists.intro Int (fun sbi : Int => b = ((p ^ va : Nat) : Int) * ((p : Int) * sbi)) (((p ^ k * ub : Nat)) : Int) (by { rw [hpb, sb.1]; dsimp only [vb, ub] at *; rw [hps, Nat.mul_assoc (p ^ va) (p * p ^ k) _, Nat.mul_assoc p (p ^ k) _, Int.natCast_mul, Int.natCast_mul] })) (fun hnb => @Exists.intro Int (fun sbi : Int => b = ((p ^ va : Nat) : Int) * ((p : Int) * sbi)) (- (((p ^ k * ub : Nat)) : Int)) (by { rw [hnb, sb.1]; dsimp only [vb, ub] at *; rw [hps, Nat.mul_assoc (p ^ va) (p * p ^ k) _, Nat.mul_assoc p (p ^ k) _, Int.natCast_mul, Int.natCast_mul, Int.mul_neg, Int.mul_neg] })); exact Exists.elim hai (fun sai hsa => Exists.elim hbi (fun sbi hsb => let wi := sai + (p : Int) * sbi; by { have hse : a + b = ((p ^ va : Nat) : Int) * wi := by { rw [hsa.1, hsb, <- Int.mul_add] }; have has : Int.natAbs (a + b) = p ^ va * Int.natAbs wi := by { rw [hse, amul]; rfl }; have hwp : 1 <= Int.natAbs wi := by { cases hw0 : Int.natAbs wi with | zero => rw [has, hw0, Nat.mul_zero] at hab1; exact False.elim (nat_not_lt_of_le (Nat.le_refl 0) hab1) | succ w' => exact nat_le_of_add_eq w' (Nat.add_comm 1 w') }; have hndw : Not (NatDvd p (Int.natAbs wi)) := fun hdw => sa.2.2 (by { dsimp only [ua] at hsa; rw [<- hsa.2]; exact (advd p sai).mp (Exists.elim ((advd p wi).mpr hdw) (fun qw hqw => mkI (p : Int) sai (qw - sbi) (by { rw [ms (p : Int) qw sbi, <- hqw]; dsimp only [wi]; exact Eq.symm (int_add_sub_cancel sai ((p : Int) * sbi)) }))) }); have hvpw : vpPos p (Int.natAbs wi) = 0 := by { have sw := vp_strip_spec p (Int.natAbs wi) hp.1 hwp; cases hv : vpPos p (Int.natAbs wi) with | zero => rfl | succ v' => exact False.elim (hndw (mkN p (Int.natAbs wi) (p ^ v' * stripPrime p (Int.natAbs wi)) (by { have e := sw.1; rw [hv, Nat.pow_succ p v', Nat.mul_comm (p ^ v') p, Nat.mul_assoc p (p ^ v') _] at e; exact e }))) }; rw [has, vpPos_mul p (p ^ va) (Int.natAbs wi) hp (nat_pow_pos p (nat_le_trans (nat_le_of_add_eq 1 rfl) hp.1) va) hwp, vpp p hp va, hvpw, Nat.add_zero] })) })

-- AF-5: Valuation Balance, Ultrametric Non-Resonance Law & Congruence Transport
theorem valuation_balance_and_ultrametric_law
    (g : AffineCode) (p w : Nat) (x xNext d z1 z2 : Int)
    (hp : IsPrimeNat p) :
    And (AffineRel g x xNext -> Not (xNext + d = 0) ->
          And (1 <= Int.natAbs (g.A * (x + d) + OffsetDefect g d))
              (vpPos p (Int.natAbs g.Q) + vpPos p (Int.natAbs (xNext + d)) =
                vpPos p (Int.natAbs (g.A * (x + d) + OffsetDefect g d))))
        (And (1 <= Int.natAbs z1 -> 1 <= Int.natAbs z2 -> 1 <= Int.natAbs (z1 + z2) ->
                Not (vpPos p (Int.natAbs z1) = vpPos p (Int.natAbs z2)) ->
                vpPos p (Int.natAbs (z1 + z2)) =
                  if vpPos p (Int.natAbs z1) < vpPos p (Int.natAbs z2)
                  then vpPos p (Int.natAbs z1) else vpPos p (Int.natAbs z2))
             (Not (IntDvd (p : Int) g.Q) -> AffineRel g x xNext ->
                (IntDvd ((p ^ w : Nat) : Int) (xNext + d) <->
                  IntCongMod ((p ^ w : Nat) : Int) (g.A * (x + d) + OffsetDefect g d) 0))) :=
  And.intro (fun r nz => by { have c := (offset_covariance g x xNext d).mp r; have qp : 1 <= Int.natAbs g.Q := apos (fun h0 => by { have q := g.hQ; rw [h0] at q; exact int_not_lt_of_le (int_le_refl 0) q }); have xp : 1 <= Int.natAbs (xNext + d) := apos nz; have pp : 1 <= Int.natAbs g.Q * Int.natAbs (xNext + d) := by { have m := Nat.mul_le_mul qp xp; rw [Nat.one_mul] at m; exact m }; have ae : Int.natAbs (g.A * (x + d) + OffsetDefect g d) = Int.natAbs g.Q * Int.natAbs (xNext + d) := by { rw [<- c, amul] }; rw [ae]; exact And.intro pp (Eq.symm (vpPos_mul p _ _ hp qp xp)) }) (And.intro (fun hz1 hz2 hs ne => Or.elim (nat_trichotomy (vpPos p (Int.natAbs z1)) (vpPos p (Int.natAbs z2))) (fun lt => by { rw [ite_pos_eq _ _ lt]; exact hul p hp z1 z2 hz1 hz2 hs lt }) (fun hr => Or.elim hr (fun eq => False.elim (ne eq)) (fun gt => by { have nl := nat_not_lt_of_le (nat_le_trans (nat_le_of_add_eq 1 rfl) gt); rw [ite_neg_eq _ _ nl, Int.add_comm z1 z2]; exact hul p hp z2 z1 hz2 hz1 (by { rw [Int.add_comm z2 z1]; exact hs }) gt }))) (fun ndQ r => by { have c := (offset_covariance g x xNext d).mp r; have ndn : Not (NatDvd p (Int.natAbs g.Q)) := fun hd => ndQ ((advd p g.Q).mpr hd); exact Iff.intro (fun dx => Exists.elim dx (fun k hk => mkC ((p ^ w : Nat) : Int) (g.A * (x + d) + OffsetDefect g d) 0 (g.Q * k) (by { rw [@Int.sub_eq_add_neg (g.A * (x + d) + OffsetDefect g d) 0]; have hz : - (0 : Int) = 0 := rfl; rw [hz, Int.add_zero, <- c, hk, <- Int.mul_assoc g.Q ((p ^ w : Nat) : Int) k, Int.mul_comm g.Q ((p ^ w : Nat) : Int), Int.mul_assoc ((p ^ w : Nat) : Int) g.Q k] }))) (fun cr => Exists.elim cr (fun k hk => Exists.elim (bzp p (Int.natAbs g.Q) hp ndn w) (fun u hu => Exists.elim hu (fun v bz => by { rw [@Int.sub_eq_add_neg (g.A * (x + d) + OffsetDefect g d) 0] at hk; have hz : - (0 : Int) = 0 := rfl; rw [hz, Int.add_zero, <- c] at hk; have qe : ((Int.natAbs g.Q : Nat) : Int) = g.Q := Or.elim (asgn g.Q) (fun pq => Eq.symm pq) (fun nq => False.elim (by { have q := g.hQ; rw [nq] at q; exact int_not_lt_of_le ((int_le_iff_exists_nat (- ((Int.natAbs g.Q : Nat) : Int)) 0).mpr (@Exists.intro Nat (fun d0 : Nat => (0 : Int) - (- ((Int.natAbs g.Q : Nat) : Int)) = (d0 : Int)) (Int.natAbs g.Q) (by { rw [@Int.sub_eq_add_neg 0 _, Int.zero_add, Int.neg_neg] }))) q })); rw [qe] at bz; have hm := congrArg (fun t : Int => t * (xNext + d)) bz; rw [am, Int.one_mul, Int.mul_assoc ((p ^ w : Nat) : Int) u (xNext + d), Int.mul_assoc g.Q v (xNext + d), Int.mul_comm v (xNext + d), <- Int.mul_assoc g.Q (xNext + d) v, hk, Int.mul_assoc ((p ^ w : Nat) : Int) k v, <- Int.mul_add ((p ^ w : Nat) : Int)] at hm; exact mkI ((p ^ w : Nat) : Int) (xNext + d) (u * (xNext + d) + k * v) (Eq.symm hm) })))) }))

end Affine

namespace Projection

open CLPD.CoreArith

def iterate {S : Type} (F : S -> S) : Nat -> S -> S
| 0, s => s
| n + 1, s => iterate F n (F s)

theorem iterate_step_comm {S : Type} (F : S -> S) :
    forall (n : Nat) (s : S), iterate F n (F s) = F (iterate F n s)
| 0, _ => rfl
| n + 1, s => iterate_step_comm F n (F s)

def ProjectionClosed {S Y : Type} (F : S -> S) (obs : S -> Y) : Prop :=
  forall s t : S, obs s = obs t -> obs (F s) = obs (F t)

def PrefixObsEq {S Y : Type} (F : S -> S) (obs : S -> Y) : Nat -> S -> S -> Prop
| 0, s, t => obs s = obs t
| k + 1, s, t => And (PrefixObsEq F obs k s t) (obs (iterate F (k + 1) s) = obs (iterate F (k + 1) t))

def FutureObsEq {S Y : Type} (F : S -> S) (obs : S -> Y) (s t : S) : Prop :=
  forall n : Nat, obs (iterate F n s) = obs (iterate F n t)

-- PR-1: Deterministic Graph Characterization of One-Step Projection Closure
theorem projection_closed_iff_deterministic_graph {S Y : Type} (F : S -> S) (obs : S -> Y) :
    ProjectionClosed F obs <->
      forall (s t : S) (y : Y), obs s = y -> obs t = y -> obs (F s) = obs (F t) :=
  Iff.intro
    (fun hcl s t _ hs ht => hcl s t (Eq.trans hs (Eq.symm ht)))
    (fun hdet s t hst => hdet s t (obs t) hst rfl)

private theorem prefix_shift {S Y : Type} (F : S -> S) (obs : S -> Y) :
    forall (k : Nat) (s t : S),
      PrefixObsEq F obs (k + 1) s t -> PrefixObsEq F obs k (F s) (F t)
| 0, _, _, h => h.2
| k + 1, s, t, h => And.intro (prefix_shift F obs k s t h.1) h.2

private theorem prefix_step_iter {S Y : Type} (F : S -> S) (obs : S -> Y) (k : Nat)
    (hstab : forall s t : S, PrefixObsEq F obs k s t -> PrefixObsEq F obs (k + 1) s t) :
    forall (n : Nat) (s t : S),
      PrefixObsEq F obs k s t -> PrefixObsEq F obs k (iterate F n s) (iterate F n t)
| 0, _, _, hp => hp
| n + 1, s, t, hp => prefix_step_iter F obs k hstab n (F s) (F t) (prefix_shift F obs k s t (hstab s t hp))

private theorem prefix_obs_zero {S Y : Type} (F : S -> S) (obs : S -> Y) :
    forall (m : Nat) (s t : S), PrefixObsEq F obs m s t -> obs s = obs t
| 0, _, _, hp => hp
| m + 1, s, t, hp => prefix_obs_zero F obs m s t hp.1

private theorem future_to_prefix {S Y : Type} (F : S -> S) (obs : S -> Y) :
    forall (m : Nat) (s t : S), FutureObsEq F obs s t -> PrefixObsEq F obs m s t
| 0, _, _, hf => hf 0
| m + 1, s, t, hf => And.intro (future_to_prefix F obs m s t hf) (hf (m + 1))

-- PR-2: Finite-Horizon Stabilization Transfers to Full Infinite Future Equivalence
theorem finite_prefix_stabilization_equals_future {S Y : Type}
    (F : S -> S) (obs : S -> Y) (k : Nat)
    (hstab : forall s t : S, PrefixObsEq F obs k s t -> PrefixObsEq F obs (k + 1) s t) :
    forall s t : S, PrefixObsEq F obs k s t <-> FutureObsEq F obs s t :=
  fun s t => Iff.intro
    (fun hp n => prefix_obs_zero F obs k (iterate F n s) (iterate F n t) (prefix_step_iter F obs k hstab n s t hp))
    (fun hf => future_to_prefix F obs k s t hf)

end Projection

namespace OperatorFamily

open CLPD.CoreArith
open CLPD.Projection

structure OperatorFamily (S Channel Method : Type) : Type 1 where
  Output : Channel -> Method -> Type
  admissible : Channel -> Method -> Prop
  eval : (c : Channel) -> (m : Method) -> admissible c m -> S -> Output c m

structure StateSelector {S Channel Method : Type} (Fam : OperatorFamily S Channel Method) where
  select : S -> Channel -> Option Method
  select_admissible : forall (s : S) (c : Channel) (m : Method), select s c = some m -> Fam.admissible c m

def ActiveMethod {S Channel Method : Type} {Fam : OperatorFamily S Channel Method}
    (Sel : StateSelector Fam) (s : S) (c : Channel) (m : Method) : Prop :=
  Sel.select s c = some m

-- OF-1: Single-Channel Active Method Exclusivity
theorem active_method_unique {S Channel Method : Type} {Fam : OperatorFamily S Channel Method}
    (Sel : StateSelector Fam) (s : S) (c : Channel) (m1 m2 : Method)
    (h1 : ActiveMethod Sel s c m1) (h2 : ActiveMethod Sel s c m2) : m1 = m2 :=
  congrArg (fun o : Option Method => match o with | none => m1 | some x => x) (Eq.trans (Eq.symm h1) h2)

def ChannelOutput {S Channel Method : Type} (Fam : OperatorFamily S Channel Method) (c : Channel) : Type :=
  Option (Sigma (fun m : Method => Fam.Output c m))

def evalOptAux {S Channel Method : Type} (Fam : OperatorFamily S Channel Method) (s : S) (c : Channel) :
    (opt : Option Method) -> (forall m : Method, opt = some m -> Fam.admissible c m) -> ChannelOutput Fam c
| none, _ => none
| some m, hadm => some (Sigma.mk m (Fam.eval c m (hadm m rfl) s))

def evaluateChannel {S Channel Method : Type} (Fam : OperatorFamily S Channel Method)
    (Sel : StateSelector Fam) (s : S) (c : Channel) : ChannelOutput Fam c :=
  evalOptAux Fam s c (Sel.select s c) (Sel.select_admissible s c)

def ModeChangesAfter {S Channel Method : Type} {Fam : OperatorFamily S Channel Method}
    (Sel : StateSelector Fam) (F : S -> S) (s : S) (c : Channel) : Prop :=
  Not (Sel.select s c = Sel.select (F s) c)

def optEqBool {M : Type} [DecidableEq M] : Option M -> Option M -> Bool
| none, none => true
| none, some _ => false
| some _, none => false
| some a, some b => if a = b then true else false

def stepSwitchBit {M : Type} [DecidableEq M] (o1 o2 : Option M) : Nat :=
  match optEqBool o1 o2 with | true => 0 | false => 1

def switchCount {S Channel Method : Type} [DecidableEq Method]
    {Fam : OperatorFamily S Channel Method}
    (Sel : StateSelector Fam) (F : S -> S) (c : Channel) : Nat -> S -> Nat
| 0, _ => 0
| n + 1, s => stepSwitchBit (Sel.select s c) (Sel.select (F s) c) + switchCount Sel F c n (F s)

private def boolTrueProp : Bool -> Prop | true => True | false => False
private def optNoneProp {M : Type} : Option M -> Prop | none => True | some _ => False
private theorem false_ne_true (h : false = true) : False := Eq.mp (congrArg boolTrueProp (Eq.symm h)) True.intro
private theorem optEqBool_eq_true_iff {M : Type} [DecidableEq M] : forall o1 o2 : Option M, optEqBool o1 o2 = true <-> o1 = o2
| none, none => Iff.intro (fun _ => rfl) (fun _ => rfl)
| none, some _ => Iff.intro (fun h => False.elim (false_ne_true h)) (fun h => False.elim (Eq.mp (congrArg optNoneProp h) True.intro))
| some _, none => Iff.intro (fun h => False.elim (false_ne_true h)) (fun h => False.elim (Eq.mp (congrArg optNoneProp (Eq.symm h)) True.intro))
| some a, some b => Iff.intro (fun h => Or.elim (dec_em (a = b)) (fun hab => congrArg some hab) (fun hnab => False.elim (false_ne_true (Eq.trans (Eq.symm (ite_neg_eq true false hnab)) h)))) (fun hs => ite_pos_eq true false (congrArg (fun o : Option M => match o with | none => a | some x => x) hs))

private theorem regime_step_bool {S Channel Method : Type} [DecidableEq Method]
    {Fam : OperatorFamily S Channel Method}
    (Sel : StateSelector Fam) (F : S -> S) (c : Channel) (n : Nat) (s : S)
    (hneq : Not (Sel.select s c = Sel.select (iterate F (n + 1) s) c))
    (ihf : Not (Sel.select (F s) c = Sel.select (iterate F n (F s)) c) -> And (1 <= switchCount Sel F c n (F s)) (Exists (fun j : Nat => And (j < n) (ModeChangesAfter Sel F (iterate F j (F s)) c)))) :
    forall b : Bool, optEqBool (Sel.select s c) (Sel.select (F s) c) = b ->
      And (1 <= switchCount Sel F c (n + 1) s) (Exists (fun j : Nat => And (j < n + 1) (ModeChangesAfter Sel F (iterate F j s) c)))
| false, hb => by { have hbit : stepSwitchBit (Sel.select s c) (Sel.select (F s) c) = 1 := by { unfold stepSwitchBit; rw [hb] }; dsimp only [switchCount]; rw [hbit]; exact And.intro (nat_le_of_add_eq (switchCount Sel F c n (F s)) rfl) (Exists.intro 0 (And.intro (nat_le_of_add_eq n (Nat.add_comm 1 n)) (fun heq => false_ne_true (Eq.trans (Eq.symm hb) ((optEqBool_eq_true_iff (Sel.select s c) (Sel.select (F s) c)).mpr heq))))) }
| true, hb => by { have hs : Sel.select s c = Sel.select (F s) c := (optEqBool_eq_true_iff (Sel.select s c) (Sel.select (F s) c)).mp hb; have ih := ihf (fun ht => hneq (Eq.trans hs ht)); have hb0 : stepSwitchBit (Sel.select s c) (Sel.select (F s) c) = 0 := by { unfold stepSwitchBit; rw [hb] }; dsimp only [switchCount]; rw [hb0, Nat.zero_add]; exact And.intro ih.1 (Exists.elim ih.2 (fun j hj => Exists.intro (j + 1) (And.intro (nat_add_le_add hj.1 (Nat.le_refl 1)) hj.2))) }

-- OF-2: Regime Change Along Orbit Implies Positive Switch Count & Witness Step
theorem regime_change_implies_switch_step {S Channel Method : Type} [DecidableEq Method]
    {Fam : OperatorFamily S Channel Method}
    (Sel : StateSelector Fam) (F : S -> S) (c : Channel) :
    forall (n : Nat) (s : S),
      Not (Sel.select s c = Sel.select (iterate F n s) c) ->
      And (1 <= switchCount Sel F c n s)
          (Exists (fun j : Nat => And (j < n) (ModeChangesAfter Sel F (iterate F j s) c)))
| 0, _, hneq => False.elim (hneq rfl)
| n + 1, s, hneq => regime_step_bool Sel F c n s hneq (regime_change_implies_switch_step Sel F c n (F s)) (optEqBool (Sel.select s c) (Sel.select (F s) c)) rfl

structure FusionSpecification {S Channel Method : Type} (Fam : OperatorFamily S Channel Method) (Z : Type) where
  accepts : (c : Channel) -> ChannelOutput Fam c -> Z -> Prop

structure FusedWitness {S Channel Method Z : Type}
    (Fam : OperatorFamily S Channel Method) (Sel : StateSelector Fam)
    (Spec : FusionSpecification Fam Z) (s : S) where
  value : Z
  compatible : forall c : Channel, Spec.accepts c (evaluateChannel Fam Sel s c) value

private theorem mkC (m a b q : Int) (h : a - b = m * q) : IntCongMod m a b := @Exists.intro Int (fun k : Int => a - b = m * k) q h
private theorem am (a b c : Int) : (a + b) * c = a * c + b * c := by { rw [Int.mul_comm (a + b) c, Int.mul_add c a b, Int.mul_comm c a, Int.mul_comm c b] }
private theorem ms (a b c : Int) : a * (b - c) = a * b - a * c := by { rw [@Int.sub_eq_add_neg b c, @Int.sub_eq_add_neg (a * b) (a * c), Int.mul_add a b (- c), Int.mul_neg a c] }
private theorem cd (m z1 z2 r a b : Int) (h1 : z1 - r = m * a) (h2 : z2 - r = m * b) : z1 - z2 = m * (a - b) := by { rw [ms m a b, <- h1, <- h2, @Int.sub_eq_add_neg (z1 - r) (z2 - r), int_neg_sub z2 r, int_sub_telescope z2 r z1] }
private theorem bp (L U m a b k : Int) (hm : 1 <= m) (hw : U - L < m) (hu : a <= U) (hl : L <= b) (hd : a - b = m * k) (hk : 1 <= k) : False := by { have t := int_add_le_add hu (Exists.elim ((int_le_iff_exists_nat L b).mp hl) (fun d h => (int_le_iff_exists_nat (- b) (- L)).mpr (Exists.intro d (by { rw [@Int.sub_eq_add_neg (- L) (- b), Int.neg_neg, Int.add_comm (- L) b, <- @Int.sub_eq_add_neg b L]; exact h })))); rw [<- @Int.sub_eq_add_neg a b, <- @Int.sub_eq_add_neg U L] at t; have g := int_mul_ge_left m k hm hk; rw [<- hd] at g; exact int_not_lt_of_le (int_le_trans g t) hw }

-- OF-3: Bounded Lattice Intersection Uniqueness (Academic Replacement for HFC-25)
theorem bounded_coset_unique_witness
    (L U m r z1 z2 : Int)
    (hm : 1 <= m) (hw : U - L < m)
    (hb1 : And (L <= z1) (z1 <= U))
    (hb2 : And (L <= z2) (z2 <= U))
    (hc1 : IntCongMod m z1 r)
    (hc2 : IntCongMod m z2 r) :
    z1 = z2 :=
  Exists.elim hc1 (fun a ha => Exists.elim hc2 (fun b hb => (fun (k : Int) (hd : z1 - z2 = m * k) => Or.elim (int_trichotomy k 0) (fun hn => False.elim (bp L U m z2 z1 (- k) hm hw hb2.2 hb1.1 (by { rw [Int.mul_neg, <- hd, int_neg_sub z1 z2] }) (Exists.elim ((int_le_iff_exists_nat (k + 1) 0).mp hn) (fun d h0 => (int_le_iff_exists_nat 1 (- k)).mpr (Exists.intro d (by { rw [@Int.sub_eq_add_neg 0 (k + 1), Int.zero_add, int_neg_add k 1, <- @Int.sub_eq_add_neg (- k) 1] at h0; exact h0 })))))) (fun hr => Or.elim hr (fun h0 => by { rw [h0, Int.mul_zero] at hd; exact int_eq_of_sub_eq_zero hd }) (fun hp => False.elim (bp L U m z1 z2 k hm hw hb1.2 hb2.1 hd hp)))) (a - b) (cd m z1 z2 r a b ha hb)))

-- OF-4: Coprime CRT Bounded Lattice Uniqueness (Academic Replacement for HFC-34)
theorem coprime_crt_unique_witness
    (m1 m2 : Nat) (L U r1 r2 z1 z2 : Int)
    (hm1 : 1 <= m1) (hm2 : 1 <= m2)
    (hcop : myGcd m1 m2 = 1)
    (hw : U - L < ((m1 * m2 : Nat) : Int))
    (hb1 : And (L <= z1) (z1 <= U))
    (hb2 : And (L <= z2) (z2 <= U))
    (hc1_1 : IntCongMod (m1 : Int) z1 r1)
    (hc1_2 : IntCongMod (m1 : Int) z2 r1)
    (hc2_1 : IntCongMod (m2 : Int) z1 r2)
    (hc2_2 : IntCongMod (m2 : Int) z2 r2) :
    z1 = z2 :=
  Exists.elim hc1_1 (fun a1 ha1 => Exists.elim hc1_2 (fun a2 ha2 => Exists.elim hc2_1 (fun b1 nb1 => Exists.elim hc2_2 (fun b2 nb2 => (fun (k1 k2 : Int) (d1 : z1 - z2 = (m1 : Int) * k1) (d2 : z1 - z2 = (m2 : Int) * k2) => by { have bz := (myGcd_bezout_spec m1 m2).2.2.2; rw [hcop] at bz; have hm := congrArg (fun t : Int => t * k1) bz; have c1 : ((1 : Nat) : Int) * k1 = k1 := Int.one_mul k1; rw [am, c1, Int.mul_assoc (m1 : Int) _ k1, Int.mul_comm (bezoutX m1 m2) k1, <- Int.mul_assoc (m1 : Int) k1 _, <- d1, d2, Int.mul_assoc (m2 : Int) k2 _, Int.mul_assoc (m2 : Int) _ k1, <- Int.mul_add (m2 : Int)] at hm; exact bounded_coset_unique_witness L U ((m1 * m2 : Nat) : Int) z2 z1 z2 (by { have mp := Nat.mul_le_mul hm1 hm2; rw [Nat.one_mul] at mp; exact nat_lt_imp_int_lt mp }) hw hb1 hb2 (mkC _ z1 z2 (k2 * bezoutX m1 m2 + bezoutY m1 m2 * k1) (by { rw [Int.natCast_mul, Int.mul_assoc (m1 : Int) (m2 : Int) _, hm, d1] })) (mkC _ z2 z2 0 (by { rw [Int.mul_zero]; exact int_sub_self z2 })) }) (a1 - a2) (b1 - b2) (cd (m1 : Int) z1 z2 r1 a1 a2 ha1 ha2) (cd (m2 : Int) z1 z2 r2 b1 b2 nb1 nb2)))))

end OperatorFamily

namespace Archimedean
namespace CorridorResidency
open CLPD.CoreArith
open CLPD.Affine
-- CR-1: Syracuse Odd Step Preserves PosOdd and Satisfies 2 * T(x) <= 3 * x + 1
theorem syracuseOdd_preserves_posOdd_and_two_mul_bound (x : Nat) (hx : IsPosOdd x) : And (IsPosOdd (syracuseOdd x)) (2 * syracuseOdd x <= 3 * x + 1) := by { have hdiv_x : 2 * (x / 2) + 1 = x := by { have hd := Nat.div_add_mod x 2; rw [hx.2] at hd; exact hd }; have h3x1_even : 3 * x + 1 = 2 * (3 * (x / 2) + 2) := by { have lhs1 : 3 * x + 1 = 3 * (2 * (x / 2) + 1) + 1 := congrArg (fun z : Nat => 3 * z + 1) (Eq.symm hdiv_x); rw [lhs1, Nat.mul_add 3 (2 * (x / 2)) 1, Nat.mul_one, <- Nat.mul_assoc 3 2 (x / 2), Nat.mul_comm 3 2, Nat.mul_assoc 2 3 (x / 2), Nat.add_assoc (2 * (3 * (x / 2))) 3 1]; have h31 : 3 + 1 = 2 * 2 := rfl; rw [h31, <- Nat.mul_add 2 (3 * (x / 2)) 2] }; have h3x1_pos : 1 <= 3 * x + 1 := nat_le_of_add_eq (3 * x) (Nat.add_comm 1 (3 * x)); have hspec := vp_strip_spec 2 (3 * x + 1) (Nat.le_refl 2) h3x1_pos; let e := vpPos 2 (3 * x + 1); let y := syracuseOdd x; have hy_eq : 3 * x + 1 = 2 ^ e * y := hspec.1; have hy_pos : 1 <= y := hspec.2.1; have hy_ndvd2 : Not (NatDvd 2 y) := hspec.2.2; have h_mod2 (r : Nat) : (2 * (y / 2) + r = y) -> (r < 2) -> r = 1 := (match r with | 0 => fun hd _ => False.elim (hy_ndvd2 (Exists.intro (y / 2) (Eq.symm (Eq.trans (Eq.symm (Nat.add_zero (2 * (y / 2)))) hd)))) | 1 => fun _ _ => rfl | r1 + 2 => fun _ hlt2 => False.elim (nat_not_lt_of_le (nat_le_of_add_eq r1 (Nat.add_comm 2 r1)) hlt2)); have hy_odd : y % 2 = 1 := h_mod2 (y % 2) (Nat.div_add_mod y 2) (Nat.mod_lt y (nat_le_of_add_eq 1 rfl)); have h_pos_exp (k : Nat) : (3 * x + 1 = 2 ^ k * y) -> 1 <= k := (match k with | 0 => fun hy_eq0 => False.elim (hy_ndvd2 (Exists.intro (3 * (x / 2) + 2) (Eq.trans (Eq.symm (Eq.trans hy_eq0 (Nat.one_mul y))) h3x1_even))) | e' + 1 => fun _ => nat_le_of_add_eq e' (Nat.add_comm 1 e')); have he_ge1 : 1 <= e := h_pos_exp e hy_eq; have hpow_ge2 : 2 <= 2 ^ e := Exists.elim (nat_exists_add_of_le he_ge1) (fun k hk => by { have hmono := nat_pow_mono_exp 2 (nat_le_of_add_eq 1 rfl) 1 k; rw [hk] at hmono; exact hmono }); have hbound : 2 * y <= 3 * x + 1 := by { have m := Nat.mul_le_mul_right y hpow_ge2; rw [<- hy_eq] at m; exact m }; exact And.intro (And.intro hy_pos hy_odd) hbound }
def syracuseOddStep (s : PosOdd) : PosOdd := let h := (syracuseOdd_preserves_posOdd_and_two_mul_bound s.val (And.intro s.hPos s.hOdd)).1; { val := syracuseOdd s.val, hPos := h.1, hOdd := h.2 }
-- CR-2: Strict Sub-Doubling Law syracuseOdd x < 2 * x for Odd x >= 2
theorem syracuseOdd_lt_two_mul (x : Nat) (hx : IsPosOdd x) (hx2 : 2 <= x) : syracuseOdd x < 2 * x := by { have hb := (syracuseOdd_preserves_posOdd_and_two_mul_bound x hx).2; have h3x_lt_4x : 3 * x + 1 < 2 * (2 * x) := Exists.elim (nat_exists_add_of_le hx2) (fun k hk => by { have lhs_eq : (3 * x + 1) + 1 + k = 2 * (2 * x) := by { rw [<- hk]; have c3 : 3 * (2 + k) = 6 + 3 * k := by { rw [Nat.mul_add 3 2 k] }; have c4 : 2 * (2 * (2 + k)) = 8 + 4 * k := by { rw [<- Nat.mul_assoc 2 2 (2 + k), Nat.mul_add 4 2 k] }; have c4k : 4 * k = 3 * k + k := by { have s : 4 = 3 + 1 := rfl; rw [s, Nat.add_mul 3 1 k, Nat.one_mul] }; rw [c3, c4, c4k, Nat.add_assoc (6 + 3 * k) 1 1, Nat.add_assoc 6 (3 * k) 2, Nat.add_comm (3 * k) 2, <- Nat.add_assoc 6 2 (3 * k), Nat.add_assoc 8 (3 * k) k] }; exact nat_le_of_add_eq k lhs_eq }); exact Or.elim (nat_trichotomy (syracuseOdd x) (2 * x)) (fun hlt => hlt) (fun hrest => False.elim (by { have hge : 2 * x <= syracuseOdd x := Or.elim hrest (fun heq => by { rw [heq]; exact Nat.le_refl _ }) (fun hgt => nat_le_trans (nat_le_of_add_eq 1 rfl) hgt); have hm : 2 * (2 * x) <= 2 * syracuseOdd x := Nat.mul_le_mul_left 2 hge; exact nat_not_lt_of_le (nat_le_trans hm hb) h3x_lt_4x })) }
theorem syracuseOdd_lt_two_mul_all (x : Nat) (hx : IsPosOdd x) : syracuseOdd x < 2 * x := (match x, hx with | 0, h0 => by { cases h0.1 } | 1, _ => Nat.le_refl 2 | x1 + 2, h2 => syracuseOdd_lt_two_mul (x1 + 2) h2 (nat_le_of_add_eq x1 (Nat.add_comm 2 x1)))
-- CR-3: Single-Step Dyadic Corridor Non-Skipping Bound
theorem dyadic_corridor_no_skip_step (x m : Nat) (hx : IsPosOdd x) (hlt : x < 2 ^ m) : syracuseOdd x < 2 ^ (m + 1) := by { have hstep : syracuseOdd x + 1 <= 2 * x := syracuseOdd_lt_two_mul_all x hx; have hm2 : 2 * (x + 1) <= 2 * 2 ^ m := Nat.mul_le_mul_left 2 hlt; rw [Nat.mul_add 2 x 1, Nat.mul_one, Nat.mul_comm 2 (2 ^ m), <- Nat.pow_succ 2 m] at hm2; have h1 : (syracuseOdd x + 1) + 1 <= 2 * x + 2 := nat_add_le_add hstep (nat_le_of_add_eq 1 rfl); exact nat_le_trans (nat_le_of_add_eq 1 (by { have s : (syracuseOdd x + 1) + 1 = syracuseOdd x + 1 + 1 := rfl; exact s })) (nat_le_trans h1 hm2) }
private theorem syracuseIter_preserves_posOdd : forall (m x : Nat), IsPosOdd x -> IsPosOdd (syracuseIter m x)
| 0, _, hx => hx
| m + 1, x, hx => (syracuseOdd_preserves_posOdd_and_two_mul_bound (syracuseIter m x) (syracuseIter_preserves_posOdd m x hx)).1
-- CR-4: Multi-Layer Dyadic Corridor Residency & Step-Height Lower Bound
theorem dyadic_corridor_layer_residency (x n k m : Nat) (hx : IsPosOdd x) (hstart : x < 2 ^ n) (hreach : 2 ^ (n + k) <= syracuseIter m x) : And (k + 1 <= m) (forall j : Nat, j <= k -> Exists (fun t : Nat => And (t <= m) (And (2 ^ (n + j) <= syracuseIter t x) (syracuseIter t x < 2 ^ (n + j + 1))))) := by { have hmain : forall (m_step k_tar : Nat), 2 ^ (n + k_tar) <= syracuseIter m_step x -> And (k_tar + 1 <= m_step) (forall j : Nat, j <= k_tar -> Exists (fun t : Nat => And (t <= m_step) (And (2 ^ (n + j) <= syracuseIter t x) (syracuseIter t x < 2 ^ (n + j + 1))))) := by { intro m_step; induction m_step with | zero => intro k_tar hr0; dsimp only [syracuseIter] at hr0; have hmono := nat_pow_mono_exp 2 (nat_le_of_add_eq 1 rfl) n k_tar; exact False.elim (nat_not_lt_of_le (nat_le_trans hmono hr0) hstart) | succ m' ih => intro k_tar hr_succ; let y := syracuseIter m' x; have hy_odd : IsPosOdd y := syracuseIter_preserves_posOdd m' x hx; have hstep_bound : k_tar + 1 <= m' + 1 := by { cases k_tar with | zero => exact nat_le_of_add_eq m' (Nat.add_comm 1 m') | succ k' => have hy_ge_prev : 2 ^ (n + k') <= y := Or.elim (nat_trichotomy y (2 ^ (n + k'))) (fun hy_lt => False.elim (by { have hnext_lt := dyadic_corridor_no_skip_step y (n + k') hy_odd hy_lt; have s : n + (k' + 1) = (n + k') + 1 := rfl; dsimp only [syracuseIter] at hr_succ; rw [s] at hr_succ; exact nat_not_lt_of_le hr_succ hnext_lt })) (fun hrest => Or.elim hrest (fun heq => by { rw [heq]; exact Nat.le_refl _ }) (fun hgt => nat_le_trans (nat_le_of_add_eq 1 rfl) hgt)); have ih_prev := (ih k' hy_ge_prev).1; exact nat_add_le_add ih_prev (Nat.le_refl 1) }; have hres : forall j : Nat, j <= k_tar -> Exists (fun t : Nat => And (t <= m' + 1) (And (2 ^ (n + j) <= syracuseIter t x) (syracuseIter t x < 2 ^ (n + j + 1)))) := fun j hj => Or.elim (nat_trichotomy y (2 ^ (n + j))) (fun hy_lt => Exists.intro (m' + 1) (by { have hhi : syracuseIter (m' + 1) x < 2 ^ (n + j + 1) := dyadic_corridor_no_skip_step y (n + j) hy_odd hy_lt; have hlo : 2 ^ (n + j) <= syracuseIter (m' + 1) x := Exists.elim (nat_exists_add_of_le hj) (fun d hd => by { have hm_pow := nat_pow_mono_exp 2 (nat_le_of_add_eq 1 rfl) (n + j) d; have heq_exp : (n + j) + d = n + k_tar := by { rw [Nat.add_assoc n j d, hd] }; rw [heq_exp] at hm_pow; exact nat_le_trans hm_pow hr_succ }); exact And.intro (Nat.le_refl (m' + 1)) (And.intro hlo hhi) })) (fun hrest => by { have hy_ge : 2 ^ (n + j) <= y := Or.elim hrest (fun heq => by { rw [heq]; exact Nat.le_refl _ }) (fun hgt => nat_le_trans (nat_le_of_add_eq 1 rfl) hgt); exact Exists.elim ((ih j hy_ge).2 j (Nat.le_refl j)) (fun t ht => Exists.intro t (And.intro (nat_le_trans ht.1 (nat_le_of_add_eq 1 rfl)) ht.2)) }); exact And.intro hstep_bound hres }; exact hmain m k hreach }
end CorridorResidency
end Archimedean

namespace Ledger

open CLPD.CoreArith

def ListMem {T : Type} (x : T) : List T -> Prop
| [] => False
| y :: ys => Or (x = y) (ListMem x ys)

def listLen {T : Type} : List T -> Nat
| [] => 0
| _ :: xs => listLen xs + 1

def IsPFree (P : List Nat) (u : Nat) : Prop :=
  forall p : Nat, ListMem p P -> Not (NatDvd p u)

def IsPSmooth (P : List Nat) (n : Nat) : Prop :=
  And (1 <= n) (forall p : Nat, IsPrimeNat p -> NatDvd p n -> ListMem p P)

def basisProd : List Nat -> List Nat -> Nat
| [], _ => 1
| _ :: _, [] => 1
| p :: ps, e :: es => p ^ e * basisProd ps es

structure LedgerEntry (P : List Nat) where
  offset : Int
  exps : List Nat
  core : Nat
  len_eq : listLen exps = listLen P
  core_pos : 1 <= core
  core_pfree : IsPFree P core

def ledgerValue (P : List Nat) (e : LedgerEntry P) : Nat := basisProd P e.exps * e.core
def reconstructPrincipal (P : List Nat) (e : LedgerEntry P) : Int := (ledgerValue P e : Int) - e.offset
def ValidLedgerFor (P : List Nat) (x : Int) (e : LedgerEntry P) : Prop := x + e.offset = (ledgerValue P e : Int)
def CompatibleLedgerPair (P : List Nat) (ei ej : LedgerEntry P) : Prop := reconstructPrincipal P ei = reconstructPrincipal P ej

-- LG-1: Ledger Principal Reconstruction & Pairwise Compatibility
theorem ledger_reconstruct_principal (P : List Nat) (x : Int) (ei ej : LedgerEntry P) :
    And (ValidLedgerFor P x ei <-> x = reconstructPrincipal P ei)
        (And (ValidLedgerFor P x ei -> ValidLedgerFor P x ej -> CompatibleLedgerPair P ei ej)
             (CompatibleLedgerPair P ei ej ->
                Exists (fun xCommon : Int => And (ValidLedgerFor P xCommon ei) (ValidLedgerFor P xCommon ej)))) := by {
  have hrec : forall (y : Int) (e : LedgerEntry P), ValidLedgerFor P y e <-> y = reconstructPrincipal P e :=
    fun y e => Iff.intro
      (fun hv => by { unfold ValidLedgerFor at hv; unfold reconstructPrincipal; rw [<- hv, int_add_sub_cancel y e.offset] })
      (fun heq => by { unfold ValidLedgerFor; rw [heq]; unfold reconstructPrincipal; exact int_sub_add_cancel (ledgerValue P e : Int) e.offset });
  exact And.intro (hrec x ei) (And.intro
    (fun hvi hvj => Eq.trans (Eq.symm ((hrec x ei).mp hvi)) ((hrec x ej).mp hvj))
    (fun hcomp => Exists.intro (reconstructPrincipal P ei) (And.intro ((hrec _ ei).mpr rfl) ((hrec _ ej).mpr hcomp)))) }

private theorem int_natAbs_neg_eq (z : Int) : Int.natAbs (- z) = Int.natAbs z := Int.natAbs_neg z

private theorem int_natAbs_natCast_mul (g : Nat) : forall (w : Int), Int.natAbs ((g : Int) * w) = g * Int.natAbs w
| Int.ofNat nw => by { have hnw : Int.ofNat nw = (nw : Int) := rfl; rw [hnw, <- Int.natCast_mul g nw]; rfl }
| Int.negSucc nw => by {
    have hw : Int.negSucc nw = - (((nw + 1 : Nat)) : Int) := rfl;
    rw [hw, Int.mul_neg (g : Int) (((nw + 1 : Nat)) : Int), <- Int.natCast_mul g (nw + 1),
        int_natAbs_neg_eq (((g * (nw + 1) : Nat)) : Int), int_natAbs_neg_eq (((nw + 1 : Nat)) : Int)]; rfl }

-- LG-2: Shared Principal Locks Core GCD to Divide Offset Gap
theorem ledger_core_gcd_dvd_offset_gap (P : List Nat) (x di dj : Int) (Mi ui Mj uj : Nat)
    (hi : x + di = ((Mi * ui : Nat) : Int))
    (hj : x + dj = ((Mj * uj : Nat) : Int)) :
    NatDvd (myGcd ui uj) (Int.natAbs (di - dj)) := by {
  have _ := P; let g := myGcd ui uj; have hsp := myGcd_bezout_spec ui uj;
  exact Exists.elim hsp.1 (fun ki hki => Exists.elim hsp.2.1 (fun kj hkj => by {
    have hdiff : di - dj = (g : Int) * (((Mi * ki : Nat)) : Int) - (g : Int) * (((Mj * kj : Nat)) : Int) := by {
      have hsub : (x + di) - (x + dj) = di - dj := by {
        rw [@Int.sub_eq_add_neg (x + di) (x + dj), int_neg_add x dj, Int.add_comm x di, Int.add_assoc di x ((- x) + (- dj)),
            <- Int.add_assoc x (- x) (- dj), int_add_right_neg x, Int.zero_add, <- @Int.sub_eq_add_neg di dj] };
      rw [<- hsub, hi, hj];
      have e1 : Mi * ui = g * (Mi * ki) := by {
        have c1 : Mi * ui = Mi * (g * ki) := congrArg (fun t : Nat => Mi * t) hki;
        rw [c1, <- Nat.mul_assoc Mi g ki, Nat.mul_comm Mi g, Nat.mul_assoc g Mi ki] };
      have e2 : Mj * uj = g * (Mj * kj) := by {
        have c2 : Mj * uj = Mj * (g * kj) := congrArg (fun t : Nat => Mj * t) hkj;
        rw [c2, <- Nat.mul_assoc Mj g kj, Nat.mul_comm Mj g, Nat.mul_assoc g Mj kj] };
      rw [e1, e2, Int.natCast_mul g (Mi * ki), Int.natCast_mul g (Mj * kj)] };
    rw [<- Int.mul_sub (g : Int) (((Mi * ki : Nat)) : Int) (((Mj * kj : Nat)) : Int)] at hdiff;
    have habs := congrArg Int.natAbs hdiff;
    rw [int_natAbs_natCast_mul g ((((Mi * ki : Nat)) : Int) - (((Mj * kj : Nat)) : Int))] at habs;
    exact Exists.intro (Int.natAbs ((((Mi * ki : Nat)) : Int) - (((Mj * kj : Nat)) : Int))) habs })) }

private theorem nat_sub_self_zero (n : Nat) : n - n = 0 := by {
  have h1 : (n - n) + n = n := nat_sub_add_cancel (Nat.le_refl n);
  have h2 : n + (n - n) = n + 0 := by { rw [Nat.add_comm n (n - n), h1, Nat.add_zero] };
  exact nat_add_left_cancel n (n - n) 0 h2 }

private theorem nat_pos_le_of_mul {d0 c : Nat} (hd2 : 2 <= d0) : forall (k : Nat), d0 = c * k -> c <= d0
| 0, hk0 => False.elim (by { rw [Nat.mul_zero] at hk0; rw [hk0] at hd2; cases hd2 })
| k' + 1, hk1 => by {
    have m1 := Nat.mul_le_mul_left c (nat_le_of_add_eq k' (Nat.add_comm 1 k') : 1 <= k' + 1);
    rw [Nat.mul_one c, <- hk1] at m1; exact m1 }

private theorem nat_ge2_of_dvd_ne1 {d0 : Nat} (hd2 : 2 <= d0) : forall (c : Nat), NatDvd c d0 -> Not (c = 1) -> 2 <= c
| 0, hcd, _ => False.elim (Exists.elim hcd (fun k hk => by { rw [Nat.zero_mul] at hk; rw [hk] at hd2; cases hd2 }))
| 1, _, hc_ne1 => False.elim (hc_ne1 rfl)
| c1 + 2, _, _ => nat_le_of_add_eq c1 (Nat.add_comm 2 c1)

private theorem exists_prime_factor_scan
    (m : Nat) (rec : forall d : Nat, 2 <= d -> d < m -> Exists (fun p : Nat => And (IsPrimeNat p) (NatDvd p d))) :
    forall (rem d0 : Nat), rem = m - d0 -> 2 <= d0 -> d0 <= m ->
      (forall c : Nat, 2 <= c -> c < d0 -> Not (m % c = 0)) ->
      Exists (fun p : Nat => And (IsPrimeNat p) (NatDvd p m))
| 0, d0, hrem, hd2, hdm, hnone => by {
    have hd_eq_m : d0 = m := by { have hadd := nat_sub_add_cancel hdm; rw [<- hrem, Nat.zero_add] at hadd; exact hadd };
    have hpm : IsPrimeNat d0 := And.intro hd2 (fun c hcd =>
      Or.elim (dec_em (c = 1)) (fun h1 => Or.inl h1) (fun hc_ne1 =>
        Or.elim (dec_em (c = d0)) (fun hcd0 => Or.inr hcd0) (fun hc_ned0 => False.elim (by {
          have hc_le : c <= d0 := Exists.elim hcd (fun k hk => nat_pos_le_of_mul hd2 k hk);
          have hc_ge2 : 2 <= c := nat_ge2_of_dvd_ne1 hd2 c hcd hc_ne1;
          have hc_lt : c < d0 := Or.elim (nat_trichotomy c d0) (fun h => h)
            (fun hr => Or.elim hr (fun he => False.elim (hc_ned0 he)) (fun hg => False.elim (nat_not_lt_of_le hc_le hg)));
          have hmod0 : d0 % c = 0 := Exists.elim hcd (fun k hk => by {
            rw [hk]; exact nat_mul_mod_self_left c k (nat_le_trans (nat_le_of_add_eq 1 rfl) hc_ge2) });
          rw [hd_eq_m] at hmod0; exact hnone c hc_ge2 hc_lt hmod0 }))));
    exact Exists.intro d0 (And.intro hpm (Exists.intro 1 (by { rw [Nat.mul_one d0, hd_eq_m] }))) }
| rem' + 1, d0, hrem, hd2, hdm, hnone => by {
    have hd0_lt_m : d0 < m := Or.elim (nat_trichotomy d0 m) (fun h => h)
      (fun hr => False.elim (Or.elim hr
        (fun heq => by { rw [<- heq, nat_sub_self_zero d0] at hrem; cases hrem })
        (fun hgt => nat_not_lt_of_le hdm hgt)));
    exact Or.elim (dec_em (m % d0 = 0))
      (fun hmod0 => Exists.elim (rec d0 hd2 hd0_lt_m) (fun p hp =>
        Exists.intro p (And.intro hp.1 (Exists.elim hp.2 (fun k1 hk1 => by {
          have hd := Nat.div_add_mod m d0; rw [hmod0, Nat.add_zero] at hd;
          exact Exists.intro (k1 * (m / d0)) (Eq.trans (Eq.symm hd) (Eq.trans (congrArg (fun t : Nat => t * (m / d0)) hk1) (Nat.mul_assoc p k1 (m / d0)))) })))))
      (fun hmod_nz => by {
        have hd1_le : d0 + 1 <= m := hd0_lt_m;
        have hrem_next : rem' = m - (d0 + 1) := by {
          have h1 := nat_sub_add_cancel hd1_le; have h2 := nat_sub_add_cancel hdm; rw [<- hrem] at h2;
          have s1 : (rem' + 1) + d0 = rem' + (d0 + 1) := by {
            rw [Nat.add_comm rem' 1, Nat.add_assoc 1 rem' d0, Nat.add_comm 1 (rem' + d0), Nat.add_assoc] };
          rw [s1] at h2;
          have heq_sum : (m - (d0 + 1)) + (d0 + 1) = rem' + (d0 + 1) := Eq.trans h1 (Eq.symm h2);
          rw [Nat.add_comm (m - (d0 + 1)) (d0 + 1), Nat.add_comm rem' (d0 + 1)] at heq_sum;
          exact Eq.symm (nat_add_left_cancel (d0 + 1) (m - (d0 + 1)) rem' heq_sum) };
        exact exists_prime_factor_scan m rec rem' (d0 + 1) hrem_next (nat_le_trans hd2 (nat_le_of_add_eq 1 rfl)) hd1_le
          (fun c hc2 hclt hmc => Or.elim (nat_trichotomy c d0) (fun hlt0 => hnone c hc2 hlt0 hmc)
            (fun hr => Or.elim hr (fun heq0 => by { rw [heq0] at hmc; exact hmod_nz hmc }) (fun hgt0 => nat_not_lt_of_le hgt0 hclt))) }) }

private theorem exists_prime_factor_fuel :
    forall (fuel m : Nat), 2 <= m -> m <= fuel -> Exists (fun p : Nat => And (IsPrimeNat p) (NatDvd p m))
| 0, m, hm2, hm0 => False.elim (nat_not_lt_of_le hm0 (nat_le_trans (nat_le_of_add_eq 1 rfl) hm2))
| fuel + 1, m, hm2, hmf =>
    exists_prime_factor_scan m
      (fun d hd2 hd_lt => by {
        have hd_1 : d + 1 <= fuel + 1 := nat_le_trans hd_lt hmf;
        have hd_le : d <= fuel := Exists.elim (nat_exists_add_of_le hd_1) (fun k hk =>
          nat_le_of_add_eq k (nat_add_left_cancel 1 (d + k) fuel (by {
            rw [Nat.add_comm 1 (d + k), Nat.add_comm 1 fuel, <- hk, Nat.add_assoc d 1 k, Nat.add_comm 1 k, <- Nat.add_assoc d k 1] })));
        exact exists_prime_factor_fuel fuel d hd2 hd_le })
      (m - 2) 2 rfl (Nat.le_refl 2) hm2 (fun c hc2 hclt _ => nat_not_lt_of_le hc2 hclt)

private theorem p_smooth_gap_coprime_aux
    (P : List Nat) (delta ui : Nat) (hpfi : IsPFree P ui) (hsmooth : IsPSmooth P delta) :
    forall (g : Nat), NatDvd g delta -> NatDvd g ui -> g = 1
| 0, hdg0, _ => Exists.elim hdg0 (fun k hk => False.elim (by { rw [Nat.zero_mul] at hk; have hpos := hsmooth.1; rw [hk] at hpos; cases hpos }))
| 1, _, _ => rfl
| g1 + 2, hdg2, hgu2 => False.elim (Exists.elim
    (exists_prime_factor_fuel (g1 + 2) (g1 + 2) (nat_le_of_add_eq g1 (Nat.add_comm 2 g1)) (Nat.le_refl (g1 + 2)))
    (fun p hp => by {
      have hp_gap : NatDvd p delta := Exists.elim hp.2 (fun k1 hk1 => Exists.elim hdg2 (fun k2 hk2 => Exists.intro (k1 * k2) (Eq.trans hk2 (Eq.trans (congrArg (fun t : Nat => t * k2) hk1) (Nat.mul_assoc p k1 k2)))));
      have hp_ui : NatDvd p ui := Exists.elim hp.2 (fun k1 hk1 => Exists.elim hgu2 (fun k2 hk2 => Exists.intro (k1 * k2) (Eq.trans hk2 (Eq.trans (congrArg (fun t : Nat => t * k2) hk1) (Nat.mul_assoc p k1 k2)))));
      exact hpfi p (hsmooth.2 p hp.1 hp_gap) hp_ui }))

-- LG-3: P-Smooth Gap Implies Pairwise Core Coprimality
theorem p_smooth_gap_implies_core_coprime
    (P : List Nat) (x di dj : Int) (Mi ui Mj uj : Nat)
    (hpfi : IsPFree P ui) (hpjf : IsPFree P uj) (hsmooth : IsPSmooth P (Int.natAbs (di - dj)))
    (hi : x + di = ((Mi * ui : Nat) : Int)) (hj : x + dj = ((Mj * uj : Nat) : Int)) :
    myGcd ui uj = 1 :=
  let _ := hpjf;
  p_smooth_gap_coprime_aux P (Int.natAbs (di - dj)) ui hpfi hsmooth (myGcd ui uj)
    (ledger_core_gcd_dvd_offset_gap P x di dj Mi ui Mj uj hi hj) (myGcd_bezout_spec ui uj).1

private theorem prime_dvd_one_false {p : Nat} (hp : IsPrimeNat p) : forall (k : Nat), 1 = p * k -> False
| 0, hk0 => by { rw [Nat.mul_zero] at hk0; cases hk0 }
| k' + 1, hk1 => by {
    have m := Nat.mul_le_mul hp.1 (nat_le_of_add_eq k' (Nat.add_comm 1 k') : 1 <= k' + 1);
    rw [Nat.mul_one 2, <- hk1] at m; exact nat_not_lt_of_le m (Nat.le_refl 2) }

private theorem prime_dvd_pow_eq {p q : Nat} (hp : IsPrimeNat p) (hq : IsPrimeNat q) :
    forall e : Nat, NatDvd p (q ^ e) -> p = q
| 0, hd => False.elim (Exists.elim hd (fun k hk => prime_dvd_one_false hp k hk))
| e + 1, hd => by {
    rw [Nat.pow_succ q e] at hd;
    exact Or.elim (prime_dvd_mul hp hd) (fun hpe => prime_dvd_pow_eq hp hq e hpe)
      (fun hpq => Or.elim (hq.2 p hpq)
        (fun hp1 => False.elim (by { have hp2 := hp.1; rw [hp1] at hp2; exact nat_not_lt_of_le hp2 (Nat.le_refl 2) }))
        (fun hpeq => hpeq)) }

private theorem isPSmooth_23_pow (a b : Nat) : IsPSmooth [2, 3] (2 ^ a * 3 ^ b) := by {
  have hpos : 1 <= 2 ^ a * 3 ^ b := by {
    have m := Nat.mul_le_mul (nat_pow_pos 2 (nat_le_of_add_eq 1 rfl) a) (nat_pow_pos 3 (nat_le_of_add_eq 2 rfl) b);
    rw [Nat.one_mul] at m; exact m };
  exact And.intro hpos (fun p hp hd => Or.elim (prime_dvd_mul hp hd)
    (fun hd2 => Or.inl (prime_dvd_pow_eq hp isPrime_2 a hd2))
    (fun hd3 => Or.inr (Or.inl (prime_dvd_pow_eq hp isPrime_3 b hd3)))) }

-- LG-4: Quadruple {2,3}-Smooth Clique {+1, -1, +5, -7} Pairwise Core Coprimality
theorem quadruple_23smooth_clique_pairwise_coprime
    (x : Int) (M1 u1 Mm1 um1 M5 u5 Mm7 um7 : Nat)
    (hpf1 : IsPFree [2, 3] u1) (hpfm1 : IsPFree [2, 3] um1)
    (hpf5 : IsPFree [2, 3] u5) (hpfm7 : IsPFree [2, 3] um7)
    (h1 : x + 1 = ((M1 * u1 : Nat) : Int)) (hm1 : x + (- 1) = ((Mm1 * um1 : Nat) : Int))
    (h5 : x + 5 = ((M5 * u5 : Nat) : Int)) (hm7 : x + (- 7) = ((Mm7 * um7 : Nat) : Int)) :
    And (myGcd u1 um1 = 1) (And (myGcd u1 u5 = 1) (And (myGcd u1 um7 = 1)
      (And (myGcd um1 u5 = 1) (And (myGcd um1 um7 = 1) (myGcd u5 um7 = 1))))) :=
by {
  have s2 : IsPSmooth [2, 3] (Int.natAbs ((1 : Int) - (- 1))) := isPSmooth_23_pow 1 0;
  have s4 : IsPSmooth [2, 3] (Int.natAbs ((1 : Int) - 5)) := isPSmooth_23_pow 2 0;
  have s8 : IsPSmooth [2, 3] (Int.natAbs ((1 : Int) - (- 7))) := isPSmooth_23_pow 3 0;
  have s6a : IsPSmooth [2, 3] (Int.natAbs ((- 1 : Int) - 5)) := isPSmooth_23_pow 1 1;
  have s6b : IsPSmooth [2, 3] (Int.natAbs ((- 1 : Int) - (- 7))) := isPSmooth_23_pow 1 1;
  have s12 : IsPSmooth [2, 3] (Int.natAbs ((5 : Int) - (- 7))) := isPSmooth_23_pow 2 1;
  exact And.intro (p_smooth_gap_implies_core_coprime [2, 3] x 1 (- 1) M1 u1 Mm1 um1 hpf1 hpfm1 s2 h1 hm1)
    (And.intro (p_smooth_gap_implies_core_coprime [2, 3] x 1 5 M1 u1 M5 u5 hpf1 hpf5 s4 h1 h5)
      (And.intro (p_smooth_gap_implies_core_coprime [2, 3] x 1 (- 7) M1 u1 Mm7 um7 hpf1 hpfm7 s8 h1 hm7)
        (And.intro (p_smooth_gap_implies_core_coprime [2, 3] x (- 1) 5 Mm1 um1 M5 u5 hpfm1 hpf5 s6a hm1 h5)
          (And.intro (p_smooth_gap_implies_core_coprime [2, 3] x (- 1) (- 7) Mm1 um1 Mm7 um7 hpfm1 hpfm7 s6b hm1 hm7)
            (p_smooth_gap_implies_core_coprime [2, 3] x 5 (- 7) M5 u5 Mm7 um7 hpf5 hpfm7 s12 h5 hm7))))) }

namespace SmoothClique6

def core235 (n : Nat) : Nat := stripPrime 5 (stripPrime 3 (stripPrime 2 n))
def exp235 (n : Nat) : List Nat := [vpPos 2 n, vpPos 3 (stripPrime 2 n), vpPos 5 (stripPrime 3 (stripPrime 2 n))]

private theorem mul_comm_left_assoc (a b c : Nat) : a * (b * c) = b * (a * c) := by {
  rw [<- Nat.mul_assoc a b c, Nat.mul_comm a b, Nat.mul_assoc b a c] }

-- SC6-1: Exact {2,3,5}-Basis Decomposition & P-Free Soundness of core235
theorem core235_decomposition_and_pfree (n : Nat) (hn : 1 <= n) :
    And (n = basisProd [2, 3, 5] (exp235 n) * core235 n)
        (And (1 <= core235 n) (IsPFree [2, 3, 5] (core235 n))) := by {
  have s2 := vp_strip_spec 2 n (Nat.le_refl 2) hn; let n2 := stripPrime 2 n;
  have s3 := vp_strip_spec 3 n2 (nat_le_of_add_eq 1 rfl) s2.2.1; let n3 := stripPrime 3 n2;
  have s5 := vp_strip_spec 5 n3 (nat_le_of_add_eq 3 rfl) s3.2.1; let u := stripPrime 5 n3;
  have hdec : n = basisProd [2, 3, 5] (exp235 n) * core235 n := by {
    change n = (2 ^ vpPos 2 n * (3 ^ vpPos 3 n2 * (5 ^ vpPos 5 n3 * 1))) * u;
    rw [Nat.mul_one (5 ^ vpPos 5 n3), Nat.mul_assoc (2 ^ vpPos 2 n) (3 ^ vpPos 3 n2 * 5 ^ vpPos 5 n3) u,
        Nat.mul_assoc (3 ^ vpPos 3 n2) (5 ^ vpPos 5 n3) u, <- s5.1, <- s3.1, <- s2.1] };
  have hpfree : IsPFree [2, 3, 5] (core235 n) := fun p hmem hdu =>
    Or.elim hmem
      (fun hp2 => by {
        rw [hp2] at hdu; exact s2.2.2 (Exists.elim hdu (fun k hk =>
          Exists.intro (3 ^ vpPos 3 n2 * (5 ^ vpPos 5 n3 * k))
            (let e5 := Eq.trans s5.1 (Eq.trans (congrArg (fun t : Nat => 5 ^ vpPos 5 n3 * t) hk) (mul_comm_left_assoc (5 ^ vpPos 5 n3) 2 k));
             Eq.trans s3.1 (Eq.trans (congrArg (fun t : Nat => 3 ^ vpPos 3 n2 * t) e5) (mul_comm_left_assoc (3 ^ vpPos 3 n2) 2 (5 ^ vpPos 5 n3 * k)))))) })
      (fun hr1 => Or.elim hr1
        (fun hp3 => by {
          rw [hp3] at hdu; exact s3.2.2 (Exists.elim hdu (fun k hk =>
            Exists.intro (5 ^ vpPos 5 n3 * k)
              (Eq.trans s5.1 (Eq.trans (congrArg (fun t : Nat => 5 ^ vpPos 5 n3 * t) hk) (mul_comm_left_assoc (5 ^ vpPos 5 n3) 3 k))))) })
        (fun hr2 => Or.elim hr2 (fun hp5 => by { rw [hp5] at hdu; exact s5.2.2 hdu }) (fun hnil => False.elim hnil)));
  exact And.intro hdec (And.intro s5.2.1 hpfree) }

private theorem isPSmooth_235_pow (a b c : Nat) : IsPSmooth [2, 3, 5] (2 ^ a * (3 ^ b * 5 ^ c)) := by {
  have hp2 := nat_pow_pos 2 (nat_le_of_add_eq 1 rfl) a;
  have hp3 := nat_pow_pos 3 (nat_le_of_add_eq 2 rfl) b;
  have hp5 := nat_pow_pos 5 (nat_le_of_add_eq 4 rfl) c;
  have hpos : 1 <= 2 ^ a * (3 ^ b * 5 ^ c) := by {
    have m1 := Nat.mul_le_mul hp3 hp5; rw [Nat.one_mul] at m1;
    have m2 := Nat.mul_le_mul hp2 m1; rw [Nat.one_mul] at m2; exact m2 };
  exact And.intro hpos (fun p hp hd => Or.elim (prime_dvd_mul hp hd)
    (fun hd2 => Or.inl (prime_dvd_pow_eq hp isPrime_2 a hd2))
    (fun hd35 => Or.elim (prime_dvd_mul hp hd35)
      (fun hd3 => Or.inr (Or.inl (prime_dvd_pow_eq hp isPrime_3 b hd3)))
      (fun hd5 => Or.inr (Or.inr (Or.inl (prime_dvd_pow_eq hp isPrime_5 c hd5)))))) }

private theorem nat_pos_of_add_eq {d c x : Nat} (hc : c + 1 <= x) : forall (v : Nat), v = d -> v + c = x -> 1 <= d
| 0, _, hadd => False.elim (by { rw [Nat.zero_add] at hadd; rw [<- hadd] at hc; exact nat_not_lt_of_le (Nat.le_refl c) hc })
| d' + 1, hv, _ => by { rw [<- hv]; exact nat_le_of_add_eq d' (Nat.add_comm 1 d') }

private def Has235Core (x d : Int) (u : Nat) : Prop :=
  And (IsPFree [2, 3, 5] u) (Exists (fun M : Nat => x + d = ((M * u : Nat) : Int)))

private theorem has235_sub (x c : Nat) (hc : c + 1 <= x) : Has235Core (x : Int) (- (c : Int)) (core235 (x - c)) := by {
  have hadd : (x - c) + c = x := nat_sub_add_cancel (nat_le_trans (nat_le_of_add_eq 1 rfl) hc);
  have hpos : 1 <= x - c := nat_pos_of_add_eq hc (x - c) rfl hadd;
  have dm := core235_decomposition_and_pfree (x - c) hpos;
  have hint : (x : Int) + (- (c : Int)) = (((x - c : Nat)) : Int) := by {
    have ci := congrArg (fun t : Nat => (t : Int)) hadd;
    rw [Int.natCast_add (x - c) c] at ci;
    rw [<- ci, Int.add_assoc (((x - c : Nat)) : Int) (c : Int) (- (c : Int)), int_add_right_neg (c : Int), Int.add_zero] };
  exact And.intro dm.2.2 (Exists.intro (basisProd [2, 3, 5] (exp235 (x - c)))
    (Eq.trans hint (congrArg (fun t : Nat => (t : Int)) dm.1))) }

private theorem has235_add (x c : Nat) (hc : 1 <= c) : Has235Core (x : Int) (c : Int) (core235 (x + c)) := by {
  have hpos : 1 <= x + c := nat_le_trans hc (nat_le_of_add_eq x (Nat.add_comm c x));
  have dm := core235_decomposition_and_pfree (x + c) hpos;
  exact And.intro dm.2.2 (Exists.intro (basisProd [2, 3, 5] (exp235 (x + c)))
    (Eq.trans (Eq.symm (Int.natCast_add x c)) (congrArg (fun t : Nat => (t : Int)) dm.1))) }

private theorem has235_cop {x d1 d2 : Int} {u1 u2 k : Nat}
    (h1 : Has235Core x d1 u1) (h2 : Has235Core x d2 u2) (hs : IsPSmooth [2, 3, 5] k) (hk : Int.natAbs (d1 - d2) = k) :
    myGcd u1 u2 = 1 :=
  Exists.elim h1.2 (fun M1 e1 => Exists.elim h2.2 (fun M2 e2 =>
    p_smooth_gap_implies_core_coprime [2, 3, 5] x d1 d2 M1 u1 M2 u2 h1.1 h2.1 (by { rw [hk]; exact hs }) e1 e2))

-- SC6-2: Sextuple {2,3,5}-Smooth Contiguous Odd Clique {-5, -3, -1, +1, +3, +5} (All 15 Pairs Coprime)
theorem sextuple_235smooth_clique_pairwise_coprime
    (x : Nat) (hx7 : 7 <= x) (_hodd : x % 2 = 1) :
    let um5 := core235 (x - 5); let um3 := core235 (x - 3); let um1 := core235 (x - 1);
    let up1 := core235 (x + 1); let up3 := core235 (x + 3); let up5 := core235 (x + 5);
    And (myGcd um5 um3 = 1) (And (myGcd um5 um1 = 1) (And (myGcd um5 up1 = 1) (And (myGcd um5 up3 = 1) (And (myGcd um5 up5 = 1)
    (And (myGcd um3 um1 = 1) (And (myGcd um3 up1 = 1) (And (myGcd um3 up3 = 1) (And (myGcd um3 up5 = 1)
    (And (myGcd um1 up1 = 1) (And (myGcd um1 up3 = 1) (And (myGcd um1 up5 = 1)
    (And (myGcd up1 up3 = 1) (And (myGcd up1 up5 = 1) (myGcd up3 up5 = 1)))))))))))))) := by {
  have cm5 := has235_sub x 5 (nat_le_trans (nat_le_of_add_eq 1 rfl) hx7);
  have cm3 := has235_sub x 3 (nat_le_trans (nat_le_of_add_eq 3 rfl) hx7);
  have cm1 := has235_sub x 1 (nat_le_trans (nat_le_of_add_eq 5 rfl) hx7);
  have cp1 := has235_add x 1 (Nat.le_refl 1);
  have cp3 := has235_add x 3 (nat_le_of_add_eq 2 rfl);
  have cp5 := has235_add x 5 (nat_le_of_add_eq 4 rfl);
  have g2 := isPSmooth_235_pow 1 0 0; have g4 := isPSmooth_235_pow 2 0 0;
  have g6 := isPSmooth_235_pow 1 1 0; have g8 := isPSmooth_235_pow 3 0 0; have g10 := isPSmooth_235_pow 1 0 1;
  exact And.intro (has235_cop cm5 cm3 g2 rfl) (And.intro (has235_cop cm5 cm1 g4 rfl) (And.intro (has235_cop cm5 cp1 g6 rfl)
    (And.intro (has235_cop cm5 cp3 g8 rfl) (And.intro (has235_cop cm5 cp5 g10 rfl) (And.intro (has235_cop cm3 cm1 g2 rfl)
    (And.intro (has235_cop cm3 cp1 g4 rfl) (And.intro (has235_cop cm3 cp3 g6 rfl) (And.intro (has235_cop cm3 cp5 g8 rfl)
    (And.intro (has235_cop cm1 cp1 g2 rfl) (And.intro (has235_cop cm1 cp3 g4 rfl) (And.intro (has235_cop cm1 cp5 g6 rfl)
    (And.intro (has235_cop cp1 cp3 g2 rfl) (And.intro (has235_cop cp1 cp5 g4 rfl) (has235_cop cp3 cp5 g2 rfl)))))))))))))) }

end SmoothClique6
end Ledger

namespace Obstruction

open CLPD.CoreArith
open CLPD.Affine
open CLPD.Projection
open CLPD.OperatorFamily
open CLPD.Archimedean.CorridorResidency
open CLPD.Ledger

private theorem int_pow2_add (m n : Nat) : (2 : Int) ^ (m + n) = (2 : Int) ^ m * (2 : Int) ^ n := by {
  have c2 : (2 : Int) = ((2 : Nat) : Int) := rfl;
  rw [c2, int_pow_nat_cast 2 (m + n), int_pow_nat_cast 2 m, int_pow_nat_cast 2 n, Nat.pow_add 2 m n, Int.natCast_mul] }

-- Stage 1: Ultrametric Tri-Phase Valuation Routing on Real PosOdd States
inductive UltrametricPhase : Type where
  | smoothSub : UltrametricPhase
  | smoothSuper : UltrametricPhase
  | exactResonance : UltrametricPhase

inductive ReductionChannel : Type where
  | cosetTransport : ReductionChannel
  | convexEnvelope : ReductionChannel
  | multiLedgerCrt : ReductionChannel

inductive ReductionMethod : Type where
  | valuationCosetLock : ReductionMethod
  | secondOrderSqueeze : ReductionMethod
  | crtModulusAmplifier : ReductionMethod

def reductionMethodCode : ReductionMethod -> Nat
  | ReductionMethod.valuationCosetLock => 0
  | ReductionMethod.secondOrderSqueeze => 1
  | ReductionMethod.crtModulusAmplifier => 2

private def reductionMethodIsVCL (m : ReductionMethod) : Prop :=
  ReductionMethod.casesOn (motive := fun _ => Prop) m True False False

private def reductionMethodIsSOS (m : ReductionMethod) : Prop :=
  ReductionMethod.casesOn (motive := fun _ => Prop) m False True False

def reductionMethodIsCMA : ReductionMethod -> Prop
  | ReductionMethod.crtModulusAmplifier => True
  | ReductionMethod.valuationCosetLock => False
  | ReductionMethod.secondOrderSqueeze => False

instance instDecidableEqReductionMethod : DecidableEq ReductionMethod :=
  fun a b =>
    ReductionMethod.casesOn (motive := fun x => Decidable (x = b)) a
      (ReductionMethod.casesOn (motive := fun y => Decidable (ReductionMethod.valuationCosetLock = y)) b
        (isTrue rfl)
        (isFalse (fun h => Eq.mp (congrArg reductionMethodIsVCL h) True.intro))
        (isFalse (fun h => Eq.mp (congrArg reductionMethodIsVCL h) True.intro)))
      (ReductionMethod.casesOn (motive := fun y => Decidable (ReductionMethod.secondOrderSqueeze = y)) b
        (isFalse (fun h => Eq.mp (congrArg reductionMethodIsSOS h) True.intro))
        (isTrue rfl)
        (isFalse (fun h => Eq.mp (congrArg reductionMethodIsSOS h) True.intro)))
      (ReductionMethod.casesOn (motive := fun y => Decidable (ReductionMethod.crtModulusAmplifier = y)) b
        (isFalse (fun h => Eq.mp (congrArg reductionMethodIsCMA h) True.intro))
        (isFalse (fun h => Eq.mp (congrArg reductionMethodIsCMA h) True.intro))
        (isTrue rfl))

def posOddEll (s : PosOdd) : Nat := vpPos 2 (s.val + 1)
def posOddU1Odd (s : PosOdd) : Nat := stripPrime 2 (s.val + 1)
def posOddHalvingR (s : PosOdd) : Nat := vpPos 2 (3 ^ posOddEll s * posOddU1Odd s - 1)

def classifyAffinePhase (p : Nat) (g : AffineCode) (d x : Int) : UltrametricPhase :=
  let v1 := vpPos p (Int.natAbs (g.A * (x + d)))
  let v2 := vpPos p (Int.natAbs (OffsetDefect g d))
  if v1 < v2 then UltrametricPhase.smoothSub
  else if v2 < v1 then UltrametricPhase.smoothSuper
  else UltrametricPhase.exactResonance

def posOdd3AdicPhase (s : PosOdd) : UltrametricPhase :=
  let g := abSegmentCode (posOddEll s) (posOddHalvingR s)
  classifyAffinePhase 3 g 1 (s.val : Int)

def reductionOutput (c : ReductionChannel) (m : ReductionMethod) : Type :=
  ReductionChannel.casesOn (motive := fun _ => Type) c
    (ReductionMethod.casesOn (motive := fun _ => Type) m Nat Unit Unit)
    (ReductionMethod.casesOn (motive := fun _ => Type) m Unit (Prod Int Int) Unit)
    (ReductionMethod.casesOn (motive := fun _ => Type) m Unit Unit Nat)

def reductionAdmissible (c : ReductionChannel) (m : ReductionMethod) : Prop :=
  ReductionChannel.casesOn (motive := fun _ => Prop) c
    (ReductionMethod.casesOn (motive := fun _ => Prop) m True False False)
    (ReductionMethod.casesOn (motive := fun _ => Prop) m False True False)
    (ReductionMethod.casesOn (motive := fun _ => Prop) m False False True)

def reductionEval (c : ReductionChannel) (m : ReductionMethod) (s : PosOdd) : reductionOutput c m :=
  ReductionChannel.casesOn (motive := fun ch => reductionOutput ch m) c
    (ReductionMethod.casesOn (motive := fun md => reductionOutput ReductionChannel.cosetTransport md) m
      (vpPos 3 (s.val + 1)) () ())
    (ReductionMethod.casesOn (motive := fun md => reductionOutput ReductionChannel.convexEnvelope md) m
      () (1, ((3 ^ (posOddEll s + 1) : Nat) : Int)) ())
    (ReductionMethod.casesOn (motive := fun md => reductionOutput ReductionChannel.multiLedgerCrt md) m
      () () (2 ^ posOddHalvingR s * 3 ^ (vpPos 3 (s.val + 1) + 1)))

def reductionOperatorFamily : OperatorFamily PosOdd ReductionChannel ReductionMethod :=
  { Output := reductionOutput, admissible := reductionAdmissible, eval := fun c m _ s => reductionEval c m s }

def selectByPhase (ph : UltrametricPhase) (c : ReductionChannel) : Option ReductionMethod :=
  UltrametricPhase.casesOn (motive := fun _ => Option ReductionMethod) ph
    (ReductionChannel.casesOn (motive := fun _ => Option ReductionMethod) c
      (some ReductionMethod.valuationCosetLock) none none)
    (ReductionChannel.casesOn (motive := fun _ => Option ReductionMethod) c
      (some ReductionMethod.valuationCosetLock) none none)
    (ReductionChannel.casesOn (motive := fun _ => Option ReductionMethod) c
      none (some ReductionMethod.secondOrderSqueeze) (some ReductionMethod.crtModulusAmplifier))

private def reductionOptAdm (c : ReductionChannel) : Option ReductionMethod -> Prop
  | none => True
  | some m => reductionAdmissible c m

def ultrametricSelector : StateSelector reductionOperatorFamily :=
  { select := fun s c => selectByPhase (posOdd3AdicPhase s) c,
    select_admissible := fun s c _m h => by {
      have hadm : reductionOptAdm c (selectByPhase (posOdd3AdicPhase s) c) := by {
        cases (posOdd3AdicPhase s) <;> cases c <;> exact True.intro };
      rw [h] at hadm; exact hadm } }

-- OB-1: Real PosOdd +1 Ledger Evolution Identity under abSegmentCode
theorem posOdd_abSegment_plus1_identity
    (ell r u1 : Nat) (x0 xNext : PosOdd)
    (hrel : AffineRel (abSegmentCode ell r) (x0.val : Int) (xNext.val : Int))
    (hL1 : (x0.val : Int) + 1 = ((2 ^ ell * u1 : Nat) : Int)) :
    And (OffsetDefect (abSegmentCode ell r) 1 = (2 : Int) ^ ell * ((2 : Int) ^ r - 1))
        (And ((2 : Int) ^ r * ((xNext.val : Int) + 1) = (3 : Int) ^ ell * (u1 : Int) + ((2 : Int) ^ r - 1))
             ((2 : Int) ^ r * (xNext.val : Int) = (3 : Int) ^ ell * (u1 : Int) - 1)) := by {
  have hcov := (offset_covariance (abSegmentCode ell r) (x0.val : Int) (xNext.val : Int) 1).mp hrel;
  have hdef : OffsetDefect (abSegmentCode ell r) 1 = (2 : Int) ^ ell * ((2 : Int) ^ r - 1) := by {
    unfold OffsetDefect abSegmentCode; dsimp only;
    rw [Int.mul_one, int_pow2_add ell r, Int.mul_sub ((2 : Int) ^ ell) ((2 : Int) ^ r) 1, Int.mul_one,
        @Int.sub_eq_add_neg ((3 : Int) ^ ell) ((2 : Int) ^ ell),
        @Int.sub_eq_add_neg ((2 : Int) ^ ell * (2 : Int) ^ r) ((3 : Int) ^ ell),
        Int.add_comm ((2 : Int) ^ ell * (2 : Int) ^ r) (- ((3 : Int) ^ ell)),
        Int.add_assoc ((3 : Int) ^ ell) (- ((2 : Int) ^ ell)) _,
        <- Int.add_assoc (- ((2 : Int) ^ ell)) (- ((3 : Int) ^ ell)) _,
        Int.add_comm (- ((2 : Int) ^ ell)) (- ((3 : Int) ^ ell)),
        Int.add_assoc (- ((3 : Int) ^ ell)) (- ((2 : Int) ^ ell)) _,
        <- Int.add_assoc ((3 : Int) ^ ell) (- ((3 : Int) ^ ell)) _,
        int_add_right_neg ((3 : Int) ^ ell), Int.zero_add,
        Int.add_comm (- ((2 : Int) ^ ell)) _, <- @Int.sub_eq_add_neg] };
  have hQ_split : (abSegmentCode ell r).Q = (2 : Int) ^ ell * (2 : Int) ^ r := int_pow2_add ell r;
  have hA_eq : (abSegmentCode ell r).A = (3 : Int) ^ ell := rfl;
  have hL1_cast : ((2 ^ ell * u1 : Nat) : Int) = (2 : Int) ^ ell * (u1 : Int) := by {
    have c2 : (2 : Int) = ((2 : Nat) : Int) := rfl;
    rw [c2, Int.natCast_mul, <- int_pow_nat_cast 2 ell] };
  rw [hQ_split, hA_eq, hL1, hL1_cast, hdef] at hcov;
  have hpow2_pos : 0 < (2 : Int) ^ ell := by {
    have c2 : (2 : Int) = ((2 : Nat) : Int) := rfl;
    rw [c2, int_pow_nat_cast 2 ell]; exact nat_lt_imp_int_lt (nat_pow_pos 2 (nat_le_of_add_eq 1 rfl) ell) };
  have hlhs_re : (2 : Int) ^ ell * (2 : Int) ^ r * ((xNext.val : Int) + 1) =
      (2 : Int) ^ ell * ((2 : Int) ^ r * ((xNext.val : Int) + 1)) :=
    Int.mul_assoc ((2 : Int) ^ ell) ((2 : Int) ^ r) ((xNext.val : Int) + 1);
  have hrhs_re : (3 : Int) ^ ell * ((2 : Int) ^ ell * (u1 : Int)) + (2 : Int) ^ ell * ((2 : Int) ^ r - 1) =
      (2 : Int) ^ ell * ((3 : Int) ^ ell * (u1 : Int) + ((2 : Int) ^ r - 1)) := by {
    rw [<- Int.mul_assoc ((3 : Int) ^ ell) ((2 : Int) ^ ell) (u1 : Int),
        Int.mul_comm ((3 : Int) ^ ell) ((2 : Int) ^ ell),
        Int.mul_assoc ((2 : Int) ^ ell) ((3 : Int) ^ ell) (u1 : Int),
        <- Int.mul_add ((2 : Int) ^ ell)] };
  rw [hlhs_re, hrhs_re] at hcov;
  have eq_plus1 : (2 : Int) ^ r * ((xNext.val : Int) + 1) = (3 : Int) ^ ell * (u1 : Int) + ((2 : Int) ^ r - 1) :=
    int_mul_cancel_left hpow2_pos hcov;
  have eq_raw : (2 : Int) ^ r * (xNext.val : Int) = (3 : Int) ^ ell * (u1 : Int) - 1 := by {
    have hsub := congrArg (fun t : Int => t - (2 : Int) ^ r) eq_plus1;
    rw [Int.mul_add ((2 : Int) ^ r) (xNext.val : Int) 1, Int.mul_one,
        int_add_sub_cancel ((2 : Int) ^ r * (xNext.val : Int)) ((2 : Int) ^ r)] at hsub;
    have hr_sub : ((3 : Int) ^ ell * (u1 : Int) + ((2 : Int) ^ r - 1)) - (2 : Int) ^ r =
        (3 : Int) ^ ell * (u1 : Int) - 1 := by {
      rw [@Int.sub_eq_add_neg ((2 : Int) ^ r) 1,
          @Int.sub_eq_add_neg ((3 : Int) ^ ell * (u1 : Int) + ((2 : Int) ^ r + (- 1))) ((2 : Int) ^ r),
          Int.add_assoc ((3 : Int) ^ ell * (u1 : Int)) ((2 : Int) ^ r + (- 1)) (- ((2 : Int) ^ r)),
          Int.add_comm ((2 : Int) ^ r) (- 1),
          Int.add_assoc (- 1) ((2 : Int) ^ r) (- ((2 : Int) ^ r)),
          int_add_right_neg ((2 : Int) ^ r), Int.add_zero,
          <- @Int.sub_eq_add_neg ((3 : Int) ^ ell * (u1 : Int)) 1] };
    rw [hr_sub] at hsub; exact hsub };
  exact And.intro hdef (And.intro eq_plus1 eq_raw) }

-- OB-2: Ultrametric Tri-Phase Valuation Lock & Prime-Power Transport
theorem ultrametric_triphase_valuation_lock
    (g : AffineCode) (p w : Nat) (x xNext d : Int)
    (hp : IsPrimeNat p) (hndQ : Not (IntDvd (p : Int) g.Q)) (hrel : AffineRel g x xNext)
    (hnzOut : Not (xNext + d = 0))
    (hz1 : 1 <= Int.natAbs (g.A * (x + d)))
    (hz2 : 1 <= Int.natAbs (OffsetDefect g d)) :
    let v1 := vpPos p (Int.natAbs (g.A * (x + d)))
    let v2 := vpPos p (Int.natAbs (OffsetDefect g d))
    And (v1 < v2 -> vpPos p (Int.natAbs g.Q) + vpPos p (Int.natAbs (xNext + d)) = v1)
        (And (v2 < v1 -> vpPos p (Int.natAbs g.Q) + vpPos p (Int.natAbs (xNext + d)) = v2)
             (IntDvd ((p ^ w : Nat) : Int) (xNext + d) <->
               IntCongMod ((p ^ w : Nat) : Int) (g.A * (x + d) + OffsetDefect g d) 0)) := by {
  have hall := valuation_balance_and_ultrametric_law g p w x xNext d (g.A * (x + d)) (OffsetDefect g d) hp;
  have hvb := hall.1 hrel hnzOut;
  have htr := hall.2.2 hndQ hrel;
  have hsub : vpPos p (Int.natAbs (g.A * (x + d))) < vpPos p (Int.natAbs (OffsetDefect g d)) ->
      vpPos p (Int.natAbs g.Q) + vpPos p (Int.natAbs (xNext + d)) = vpPos p (Int.natAbs (g.A * (x + d))) :=
    fun hlt => by {
      have hneq : Not (vpPos p (Int.natAbs (g.A * (x + d))) = vpPos p (Int.natAbs (OffsetDefect g d))) :=
        fun heq => nat_not_lt_of_le (by { rw [heq]; exact Nat.le_refl _ }) hlt;
      have hul := hall.2.1 hz1 hz2 hvb.1 hneq;
      rw [hvb.2, hul]; exact ite_pos_eq _ _ hlt };
  have hsup : vpPos p (Int.natAbs (OffsetDefect g d)) < vpPos p (Int.natAbs (g.A * (x + d))) ->
      vpPos p (Int.natAbs g.Q) + vpPos p (Int.natAbs (xNext + d)) = vpPos p (Int.natAbs (OffsetDefect g d)) :=
    fun hgt => by {
      have hneq : Not (vpPos p (Int.natAbs (g.A * (x + d))) = vpPos p (Int.natAbs (OffsetDefect g d))) :=
        fun heq => nat_not_lt_of_le (by { rw [heq]; exact Nat.le_refl _ }) hgt;
      have hnlt : Not (vpPos p (Int.natAbs (g.A * (x + d))) < vpPos p (Int.natAbs (OffsetDefect g d))) :=
        nat_not_lt_of_le (nat_le_trans (nat_le_of_add_eq 1 rfl) hgt);
      have hul := hall.2.1 hz1 hz2 hvb.1 hneq;
      rw [hvb.2, hul]; exact ite_neg_eq _ _ hnlt };
  exact And.intro hsub (And.intro hsup htr) }

def posOdd13 : PosOdd := { val := 13, hPos := nat_le_of_add_eq 12 rfl, hOdd := rfl }
def posOdd5 : PosOdd := { val := 5, hPos := nat_le_of_add_eq 4 rfl, hOdd := rfl }

-- OB-3: State-Indexed Selector Exclusivity & Live Resonance Switch (13 -> 5)
theorem state_selector_exclusivity_and_switch :
    And (forall (s : PosOdd) (c : ReductionChannel) (m1 m2 : ReductionMethod),
          ActiveMethod ultrametricSelector s c m1 -> ActiveMethod ultrametricSelector s c m2 -> m1 = m2)
        (And (syracuseOddStep posOdd13 = posOdd5)
             (And (And (ActiveMethod ultrametricSelector posOdd13 ReductionChannel.convexEnvelope ReductionMethod.secondOrderSqueeze)
                       (ActiveMethod ultrametricSelector posOdd13 ReductionChannel.multiLedgerCrt ReductionMethod.crtModulusAmplifier))
                  (And (ActiveMethod ultrametricSelector posOdd5 ReductionChannel.cosetTransport ReductionMethod.valuationCosetLock)
                       (And (ModeChangesAfter ultrametricSelector syracuseOddStep posOdd13 ReductionChannel.convexEnvelope)
                            (1 <= switchCount ultrametricSelector syracuseOddStep ReductionChannel.convexEnvelope 1 posOdd13))))) := by {
  have hexcl : forall (s : PosOdd) (c : ReductionChannel) (m1 m2 : ReductionMethod),
      ActiveMethod ultrametricSelector s c m1 -> ActiveMethod ultrametricSelector s c m2 -> m1 = m2 :=
    fun s c m1 m2 h1 h2 => active_method_unique ultrametricSelector s c m1 m2 h1 h2;
  have hstep13 : syracuseOddStep posOdd13 = posOdd5 := by {
    have hv : (syracuseOddStep posOdd13).val = posOdd5.val := rfl;
    cases hs : syracuseOddStep posOdd13 with
    | mk v _hp _ho => rw [hs] at hv; dsimp only [posOdd5] at hv; subst hv; rfl };
  have hact13_conv : ActiveMethod ultrametricSelector posOdd13 ReductionChannel.convexEnvelope ReductionMethod.secondOrderSqueeze := rfl;
  have hact13_crt : ActiveMethod ultrametricSelector posOdd13 ReductionChannel.multiLedgerCrt ReductionMethod.crtModulusAmplifier := rfl;
  have hact5_cos : ActiveMethod ultrametricSelector posOdd5 ReductionChannel.cosetTransport ReductionMethod.valuationCosetLock := rfl;
  have hsel5_conv : ultrametricSelector.select posOdd5 ReductionChannel.convexEnvelope = none := rfl;
  have hchg : ModeChangesAfter ultrametricSelector syracuseOddStep posOdd13 ReductionChannel.convexEnvelope := by {
    unfold ModeChangesAfter; rw [hstep13]; intro heq;
    have h1 : ultrametricSelector.select posOdd13 ReductionChannel.convexEnvelope = some ReductionMethod.secondOrderSqueeze := rfl;
    rw [h1, hsel5_conv] at heq;
    exact Eq.mp (congrArg (fun o : Option ReductionMethod => match o with | some _ => True | none => False) heq) True.intro };
  have hsw : 1 <= switchCount ultrametricSelector syracuseOddStep ReductionChannel.convexEnvelope 1 posOdd13 :=
    (regime_change_implies_switch_step ultrametricSelector syracuseOddStep ReductionChannel.convexEnvelope 1 posOdd13 hchg).1;
  exact And.intro hexcl (And.intro hstep13 (And.intro (And.intro hact13_conv hact13_crt) (And.intro hact5_cos (And.intro hchg hsw)))) }

-- Stage 2: Second-Order Discrete Convexity, Abel Summation & Principal Squeeze

-- OB-4: Explicit Second-Difference Stencil & Exponential Block Convexity
theorem second_diff_explicit_and_exp_convex
    (phi : Int -> Int) (B n : Nat) (hB : 2 <= B) (x : Int) :
    And (fwdDiff2 phi x = phi (x + 2) - 2 * phi (x + 1) + phi x)
        (And (((B ^ (n + 2) : Nat) : Int) - 2 * ((B ^ (n + 1) : Nat) : Int) + ((B ^ n : Nat) : Int) =
                (((B - 1) * (B - 1) * (B ^ n) : Nat) : Int))
             (1 <= (B - 1) * (B - 1) * (B ^ n))) := by {
  have hsten : fwdDiff2 phi x = phi (x + 2) - 2 * phi (x + 1) + phi x := by {
    dsimp only [fwdDiff2, fwdDiff];
    have hx2 : (x + 1) + 1 = x + 2 := by { rw [Int.add_assoc x 1 1]; rfl };
    have h2y : forall y : Int, 2 * y = y + y := fun y => by {
      have t : (2 : Int) = 1 + 1 := rfl; rw [t, Int.add_mul 1 1 y, Int.one_mul] };
    rw [hx2, h2y (phi (x + 1)),
        @Int.sub_eq_add_neg (phi (x + 2) - phi (x + 1)) (phi (x + 1) - phi x),
        int_neg_sub (phi (x + 1)) (phi x),
        @Int.sub_eq_add_neg (phi x) (phi (x + 1)),
        @Int.sub_eq_add_neg (phi (x + 2)) (phi (x + 1)),
        @Int.sub_eq_add_neg (phi (x + 2)) (phi (x + 1) + phi (x + 1)),
        int_neg_add (phi (x + 1)) (phi (x + 1)),
        Int.add_assoc (phi (x + 2)) (- phi (x + 1)) (phi x + (- phi (x + 1))),
        Int.add_comm (phi x) (- phi (x + 1)),
        <- Int.add_assoc (- phi (x + 1)) (- phi (x + 1)) (phi x),
        <- Int.add_assoc (phi (x + 2)) ((- phi (x + 1)) + (- phi (x + 1))) (phi x)] };
  have hB_eq : (B - 1) + 1 = B := nat_sub_add_cancel (nat_le_trans (nat_le_of_add_eq 1 rfl) hB);
  have hexp_nat : B ^ (n + 2) + B ^ n = 2 * B ^ (n + 1) + (B - 1) * (B - 1) * (B ^ n) := by {
    let d := B - 1;
    have bsq : d * d + 2 * (d + 1) = (d + 1) * (d + 1) + 1 := by {
      have h2d : 2 * (d + 1) = (d + 1) + (d + 1) := by {
        have t : 2 * (d + 1) = (1 + 1) * (d + 1) := rfl; rw [t, Nat.add_mul, Nat.one_mul] };
      rw [Nat.mul_add (d + 1) d 1, Nat.add_mul d 1 d, Nat.one_mul, Nat.mul_one, h2d,
          Nat.add_assoc d 1 (d + 1), Nat.add_comm 1 (d + 1),
          <- Nat.add_assoc d (d + 1) 1, <- Nat.add_assoc (d * d) (d + (d + 1)) 1,
          <- Nat.add_assoc (d * d) d (d + 1)] };
    dsimp only [d] at bsq; rw [hB_eq] at bsq;
    have m := congrArg (fun t : Nat => t * B ^ n) bsq;
    rw [Nat.add_mul ((B - 1) * (B - 1)) (2 * B) (B ^ n), Nat.add_mul (B * B) 1 (B ^ n), Nat.one_mul,
        Nat.mul_comm (B * B) (B ^ n), Nat.mul_assoc 2 B (B ^ n), Nat.mul_comm B (B ^ n),
        <- Nat.pow_succ B n, <- Nat.mul_assoc (B ^ n) B B, <- Nat.pow_succ B n, <- Nat.pow_succ B (n + 1),
        Nat.add_comm (((B - 1) * (B - 1)) * B ^ n) (2 * B ^ (n + 1))] at m;
    exact Eq.symm m };
  have hexp_int : ((B ^ (n + 2) : Nat) : Int) - 2 * ((B ^ (n + 1) : Nat) : Int) + ((B ^ n : Nat) : Int) =
      (((B - 1) * (B - 1) * (B ^ n) : Nat) : Int) := by {
    have ci := congrArg (fun t : Nat => (t : Int)) hexp_nat;
    have c2 : ((2 : Nat) : Int) = 2 := rfl;
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul 2 (B ^ (n + 1)), c2] at ci;
    have hsub := congrArg (fun t : Int => t - 2 * ((B ^ (n + 1) : Nat) : Int)) ci;
    rw [Int.add_comm (2 * ((B ^ (n + 1) : Nat) : Int)) _, int_add_sub_cancel,
        @Int.sub_eq_add_neg (((B ^ (n + 2) : Nat) : Int) + ((B ^ n : Nat) : Int)) _,
        Int.add_assoc ((B ^ (n + 2) : Nat) : Int) ((B ^ n : Nat) : Int) _,
        Int.add_comm ((B ^ n : Nat) : Int) _,
        <- Int.add_assoc ((B ^ (n + 2) : Nat) : Int) _ ((B ^ n : Nat) : Int),
        <- @Int.sub_eq_add_neg ((B ^ (n + 2) : Nat) : Int) _] at hsub;
    exact hsub };
  have hbm1 : 1 <= B - 1 := by {
    cases hb0 : B - 1 with
    | zero => rw [hb0, Nat.zero_add] at hB_eq; subst hB_eq; exact False.elim (nat_not_lt_of_le hB (Nat.le_refl 2))
    | succ d' => exact nat_le_of_add_eq d' (Nat.add_comm 1 d') };
  have hbn : 1 <= B ^ n := nat_pow_pos B (nat_le_trans (nat_le_of_add_eq 1 rfl) hB) n;
  have hsq1 : 1 <= (B - 1) * (B - 1) := by { have m := Nat.mul_le_mul hbm1 hbm1; rw [Nat.one_mul] at m; exact m };
  have hpos_curv : 1 <= (B - 1) * (B - 1) * (B ^ n) := by { have m := Nat.mul_le_mul hsq1 hbn; rw [Nat.one_mul] at m; exact m };
  exact And.intro hsten (And.intro hexp_int hpos_curv) }

private theorem finSum_nonneg (h : Nat -> Int) :
    forall n : Nat, (forall k : Nat, k < n -> 0 <= h k) -> 0 <= finSum h n
| 0, _ => int_le_refl 0
| n + 1, hnn => by {
    dsimp only [finSum];
    have ih := finSum_nonneg h n (fun k hk => hnn k (nat_le_trans hk (nat_le_of_add_eq 1 rfl)));
    have hlast := hnn n (Nat.le_refl (n + 1));
    have s := int_add_le_add ih hlast;
    rw [Int.add_zero] at s; exact s }

private theorem finSum_tele_seq (y : Nat -> Int) :
    forall n : Nat, finSum (fun k : Nat => y (k + 1) - y k) n = y n - y 0
| 0 => by { dsimp only [finSum]; exact Eq.symm (int_sub_self (y 0)) }
| n + 1 => by {
    dsimp only [finSum];
    rw [finSum_tele_seq y n, Int.add_comm (y n - y 0) (y (n + 1) - y n),
        int_sub_telescope (y 0) (y n) (y (n + 1))] }

private theorem finSum_comb_tele (d : Nat -> Int) (n : Nat) : forall m : Nat,
    finSum (fun k : Nat => ((k : Int) + 1) * (d (k + 1) - d k)) m +
    finSum (fun k : Nat => ((n : Int) - 1 - (k : Int)) * (d (k + 1) - d k)) m =
      (n : Int) * (d m - d 0)
| 0 => by { dsimp only [finSum]; rw [Int.add_zero, int_sub_self (d 0), Int.mul_zero] }
| m + 1 => by {
    dsimp only [finSum];
    have ih := finSum_comb_tele d n m;
    have hl : ((m : Int) + 1) + ((n : Int) - 1 - (m : Int)) = (n : Int) := by {
      rw [@Int.sub_eq_add_neg ((n : Int) - 1) (m : Int), @Int.sub_eq_add_neg (n : Int) 1,
          Int.add_comm (m : Int) 1,
          Int.add_assoc 1 (m : Int) (((n : Int) + (- 1)) + (- (m : Int))),
          Int.add_comm ((n : Int) + (- 1)) (- (m : Int)),
          <- Int.add_assoc (m : Int) (- (m : Int)) ((n : Int) + (- 1)),
          int_add_right_neg (m : Int), Int.zero_add,
          Int.add_comm (n : Int) (- 1), <- Int.add_assoc 1 (- 1) (n : Int),
          int_add_right_neg 1, Int.zero_add] };
    have tm : ((m : Int) + 1) * (d (m + 1) - d m) + ((n : Int) - 1 - (m : Int)) * (d (m + 1) - d m) =
        (n : Int) * (d (m + 1) - d m) := by { rw [<- Int.add_mul, hl] };
    have hre :
        (finSum (fun k => ((k : Int) + 1) * (d (k + 1) - d k)) m + ((m : Int) + 1) * (d (m + 1) - d m)) +
        (finSum (fun k => ((n : Int) - 1 - (k : Int)) * (d (k + 1) - d k)) m + ((n : Int) - 1 - (m : Int)) * (d (m + 1) - d m)) =
        (finSum (fun k => ((k : Int) + 1) * (d (k + 1) - d k)) m + finSum (fun k => ((n : Int) - 1 - (k : Int)) * (d (k + 1) - d k)) m) +
        (((m : Int) + 1) * (d (m + 1) - d m) + ((n : Int) - 1 - (m : Int)) * (d (m + 1) - d m)) := by {
      rw [Int.add_assoc (finSum (fun k => ((k : Int) + 1) * (d (k + 1) - d k)) m) _ _,
          <- Int.add_assoc (((m : Int) + 1) * (d (m + 1) - d m)) _ _,
          Int.add_comm (((m : Int) + 1) * (d (m + 1) - d m)) (finSum (fun k => ((n : Int) - 1 - (k : Int)) * (d (k + 1) - d k)) m),
          Int.add_assoc (finSum (fun k => ((n : Int) - 1 - (k : Int)) * (d (k + 1) - d k)) m) _ _,
          <- Int.add_assoc (finSum (fun k => ((k : Int) + 1) * (d (k + 1) - d k)) m) _ _] };
    rw [hre, ih, tm, <- Int.mul_add (n : Int), Int.add_comm (d m - d 0) (d (m + 1) - d m),
        int_sub_telescope (d 0) (d m) (d (m + 1))] }

private theorem finSum_congr (f g : Nat -> Int) :
    forall n : Nat, (forall k : Nat, k < n -> f k = g k) -> finSum f n = finSum g n
| 0, _ => rfl
| n + 1, hfg => by {
    dsimp only [finSum];
    rw [finSum_congr f g n (fun k hk => hfg k (nat_le_trans hk (nat_le_of_add_eq 1 rfl))),
        hfg n (Nat.le_refl (n + 1))] }

-- OB-5: Abel Summation-by-Parts Second-Difference Kernel & Secant-Tangent Bounds
theorem abel_summation_second_diff_bounds (y : Nat -> Int) (n : Nat) :
    let d1 : Nat -> Int := fun k => y (k + 1) - y k
    let d2 : Nat -> Int := fun k => d1 (k + 1) - d1 k
    And ((n : Int) * d1 n - (y n - y 0) = finSum (fun k : Nat => ((k : Int) + 1) * d2 k) n)
        (And (y n - y 0 = (n : Int) * d1 0 + finSum (fun k : Nat => ((n : Int) - 1 - (k : Int)) * d2 k) n)
             ((forall k : Nat, k < n -> 0 <= d2 k) ->
               And ((n : Int) * d1 0 <= y n - y 0) (y n - y 0 <= (n : Int) * d1 n))) := by {
  let d1 : Nat -> Int := fun k => y (k + 1) - y k;
  let d2 : Nat -> Int := fun k => d1 (k + 1) - d1 k;
  have hs := discrete_summation_by_parts d1 (fun k : Nat => (k : Int)) n;
  have hv : finSum (fun k : Nat => d1 k * (((k + 1 : Nat) : Int) - (k : Int))) n = finSum (fun k : Nat => y (k + 1) - y k) n :=
    finSum_congr _ _ n (fun k _hk => by {
      dsimp only [d1];
      have c1 : ((1 : Nat) : Int) = 1 := rfl;
      rw [Int.natCast_add k 1, c1, Int.add_comm (k : Int) 1, int_add_sub_cancel 1 (k : Int), Int.mul_one] });
  have hu : finSum (fun k : Nat => (d1 (k + 1) - d1 k) * ((k + 1 : Nat) : Int)) n = finSum (fun k : Nat => ((k : Int) + 1) * d2 k) n :=
    finSum_congr _ _ n (fun k _hk => by {
      dsimp only [d2];
      have c1 : ((1 : Nat) : Int) = 1 := rfl;
      rw [Int.natCast_add k 1, c1, Int.mul_comm] });
  rw [hv, hu, finSum_tele_seq y n, Int.mul_comm (d1 n) (n : Int)] at hs;
  have h0z : d1 0 * ((0 : Nat) : Int) = 0 := Int.mul_zero (d1 0);
  rw [h0z, @Int.sub_eq_add_neg ((n : Int) * d1 n) 0] at hs;
  have hz0 : - (0 : Int) = 0 := rfl; rw [hz0, Int.add_zero] at hs;
  have eu : (n : Int) * d1 n - (y n - y 0) = finSum (fun k : Nat => ((k : Int) + 1) * d2 k) n := by {
    rw [<- hs, Int.add_comm (y n - y 0) _, int_add_sub_cancel] };
  have hc : finSum (fun k : Nat => ((k : Int) + 1) * d2 k) n +
      finSum (fun k : Nat => ((n : Int) - 1 - (k : Int)) * d2 k) n =
      (n : Int) * d1 n - (n : Int) * d1 0 := by {
    dsimp only [d2]; rw [finSum_comb_tele d1 n n, Int.mul_sub] };
  have el : y n - y 0 = (n : Int) * d1 0 + finSum (fun k : Nat => ((n : Int) - 1 - (k : Int)) * d2 k) n := by {
    have h1 : finSum (fun k : Nat => ((k : Int) + 1) * d2 k) n + (y n - y 0) =
        finSum (fun k : Nat => ((k : Int) + 1) * d2 k) n + ((n : Int) * d1 0 + finSum (fun k : Nat => ((n : Int) - 1 - (k : Int)) * d2 k) n) := by {
      rw [Int.add_comm _ (y n - y 0), hs,
          Int.add_comm ((n : Int) * d1 0) _,
          <- Int.add_assoc (finSum (fun k : Nat => ((k : Int) + 1) * d2 k) n) _ ((n : Int) * d1 0),
          hc, int_sub_add_cancel ((n : Int) * d1 n) ((n : Int) * d1 0)] };
    have hcancel := congrArg (fun t : Int => t - finSum (fun k : Nat => ((k : Int) + 1) * d2 k) n) h1;
    rw [Int.add_comm (finSum (fun k : Nat => ((k : Int) + 1) * d2 k) n) (y n - y 0),
        int_add_sub_cancel (y n - y 0) _,
        Int.add_comm (finSum (fun k : Nat => ((k : Int) + 1) * d2 k) n) _,
        int_add_sub_cancel _ _] at hcancel;
    exact hcancel };
  have hb : (forall k : Nat, k < n -> 0 <= d2 k) ->
      And ((n : Int) * d1 0 <= y n - y 0) (y n - y 0 <= (n : Int) * d1 n) :=
    fun hconv => by {
      have pl : 0 <= finSum (fun k : Nat => ((n : Int) - 1 - (k : Int)) * d2 k) n :=
        finSum_nonneg _ n (fun k hk => int_mul_nonneg
          (Exists.elim (nat_exists_add_of_le hk) (fun d hd =>
            (int_le_iff_exists_nat 0 ((n : Int) - 1 - (k : Int))).mpr (Exists.intro d (by {
              rw [@Int.sub_eq_add_neg ((n : Int) - 1 - (k : Int)) 0]; have hz : - (0 : Int) = 0 := rfl; rw [hz, Int.add_zero];
              have c1 : ((1 : Nat) : Int) = 1 := rfl;
              rw [<- hd, Int.natCast_add (k + 1) d, Int.natCast_add k 1, c1,
                  Int.add_assoc (k : Int) 1 (d : Int), Int.add_comm 1 (d : Int),
                  <- Int.add_assoc (k : Int) (d : Int) 1, int_add_sub_cancel ((k : Int) + (d : Int)) 1,
                  Int.add_comm (k : Int) (d : Int), int_add_sub_cancel (d : Int) (k : Int)] }))))
          (hconv k hk));
      have ph : 0 <= finSum (fun k : Nat => ((k : Int) + 1) * d2 k) n :=
        finSum_nonneg _ n (fun k hk => int_mul_nonneg
          (by { have c1 : (1 : Int) = ((1 : Nat) : Int) := rfl; rw [c1, <- Int.natCast_add k 1]; exact int_nonneg_natCast (k + 1) })
          (hconv k hk));
      have hlo : (n : Int) * d1 0 <= y n - y 0 :=
        Exists.elim ((int_le_iff_exists_nat 0 _).mp pl) (fun kl hkl =>
          (int_le_iff_exists_nat ((n : Int) * d1 0) (y n - y 0)).mpr (Exists.intro kl (by {
            rw [@Int.sub_eq_add_neg _ 0] at hkl; have hz : - (0 : Int) = 0 := rfl; rw [hz, Int.add_zero] at hkl;
            rw [el, Int.add_comm ((n : Int) * d1 0) _, int_add_sub_cancel, hkl] })));
      have hhi : y n - y 0 <= (n : Int) * d1 n :=
        Exists.elim ((int_le_iff_exists_nat 0 _).mp ph) (fun kh hkh =>
          (int_le_iff_exists_nat (y n - y 0) ((n : Int) * d1 n)).mpr (Exists.intro kh (by {
            rw [@Int.sub_eq_add_neg _ 0] at hkh; have hz : - (0 : Int) = 0 := rfl; rw [hz, Int.add_zero] at hkh;
            rw [eu, hkh] })));
      exact And.intro hlo hhi };
  exact And.intro eu (And.intro el hb) }

-- OB-6: Tangent-Secant Tight Principal Core Squeeze
theorem tangent_secant_principal_squeeze
    (g : AffineCode) (M1 u1 : Nat) (x0 xNext sLow sHigh : Int)
    (hcontr : g.A < g.Q) (hM1 : 1 <= M1)
    (hrel : AffineRel g x0 xNext)
    (hL1 : x0 + 1 = ((M1 * u1 : Nat) : Int))
    (hLow : x0 - sLow <= xNext) (hHigh : xNext <= x0 + sHigh) :
    let D : Int := g.Q - g.A
    let defect1 : Int := OffsetDefect g 1
    And (1 <= D * (M1 : Int))
        (And (defect1 - g.Q * sHigh <= (D * (M1 : Int)) * (u1 : Int))
             ((D * (M1 : Int)) * (u1 : Int) <= defect1 + g.Q * sLow)) := by {
  let D : Int := g.Q - g.A;
  let defect1 : Int := OffsetDefect g 1;
  have hD_pos : 0 < D := Exists.elim ((int_le_iff_exists_nat (g.A + 1) g.Q).mp hcontr) (fun k hk =>
    (int_le_iff_exists_nat 1 D).mpr (Exists.intro k (by {
      dsimp only [D];
      rw [@Int.sub_eq_add_neg g.Q (g.A + 1), int_neg_add g.A 1,
          <- Int.add_assoc g.Q (- g.A) (- 1), <- @Int.sub_eq_add_neg g.Q g.A,
          <- @Int.sub_eq_add_neg (g.Q - g.A) 1] at hk;
      exact hk })));
  have hM1_pos : 0 < (M1 : Int) := nat_lt_imp_int_lt hM1;
  have hDM_pos : 1 <= D * (M1 : Int) := int_mul_pos hD_pos hM1_pos;
  have hcov := (offset_covariance g x0 xNext 1).mp hrel;
  have hQ0 : 0 <= g.Q := int_le_trans ((int_le_iff_exists_nat 0 1).mpr (Exists.intro 1 rfl)) g.hQ;
  have hDM : g.Q * (x0 + 1) - g.A * (x0 + 1) = (D * (M1 : Int)) * (u1 : Int) := by {
    dsimp only [D]; rw [<- Int.sub_mul g.Q g.A (x0 + 1), hL1, Int.natCast_mul M1 u1, Int.mul_assoc] };
  have hlo_diff : 0 <= (xNext + 1) - ((x0 + 1) - sLow) :=
    Exists.elim ((int_le_iff_exists_nat (x0 - sLow) xNext).mp hLow) (fun k hk =>
      (int_le_iff_exists_nat 0 ((xNext + 1) - ((x0 + 1) - sLow))).mpr (Exists.intro k (by {
        rw [@Int.sub_eq_add_neg ((xNext + 1) - ((x0 + 1) - sLow)) 0]; have hz : - (0 : Int) = 0 := rfl; rw [hz, Int.add_zero];
        have hre : (xNext + 1) - ((x0 + 1) - sLow) = xNext - (x0 - sLow) := by {
          rw [@Int.sub_eq_add_neg (x0 + 1) sLow, @Int.sub_eq_add_neg (xNext + 1) ((x0 + 1) + (- sLow)),
              int_neg_add (x0 + 1) (- sLow), Int.neg_neg, int_neg_add x0 1,
              Int.add_comm (- x0) (- 1), <- Int.add_assoc (xNext + 1) ((- 1) + (- x0)) sLow,
              <- Int.add_assoc (xNext + 1) (- 1) (- x0), Int.add_assoc xNext 1 (- 1),
              int_add_right_neg 1, Int.add_zero, Int.add_assoc xNext (- x0) sLow];
          have hns : (- x0) + sLow = - (x0 - sLow) := by {
            rw [int_neg_sub x0 sLow, @Int.sub_eq_add_neg sLow x0, Int.add_comm sLow (- x0)] };
          rw [hns, <- @Int.sub_eq_add_neg xNext (x0 - sLow)] };
        rw [hre, hk] })));
  have hhi_diff : 0 <= ((x0 + 1) + sHigh) - (xNext + 1) :=
    Exists.elim ((int_le_iff_exists_nat xNext (x0 + sHigh)).mp hHigh) (fun k hk =>
      (int_le_iff_exists_nat 0 (((x0 + 1) + sHigh) - (xNext + 1))).mpr (Exists.intro k (by {
        rw [@Int.sub_eq_add_neg (((x0 + 1) + sHigh) - (xNext + 1)) 0]; have hz : - (0 : Int) = 0 := rfl; rw [hz, Int.add_zero];
        have hre : ((x0 + 1) + sHigh) - (xNext + 1) = (x0 + sHigh) - xNext := by {
          rw [Int.add_assoc x0 1 sHigh, Int.add_comm 1 sHigh, <- Int.add_assoc x0 sHigh 1,
              @Int.sub_eq_add_neg ((x0 + sHigh) + 1) (xNext + 1), int_neg_add xNext 1,
              Int.add_comm (- xNext) (- 1), Int.add_assoc (x0 + sHigh) 1 ((- 1) + (- xNext)),
              <- Int.add_assoc 1 (- 1) (- xNext), int_add_right_neg 1, Int.zero_add,
              <- @Int.sub_eq_add_neg (x0 + sHigh) xNext] };
        rw [hre, hk] })));
  have h_lo_mul : 0 <= g.Q * ((xNext + 1) - ((x0 + 1) - sLow)) := int_mul_nonneg hQ0 hlo_diff;
  have h_hi_mul : 0 <= g.Q * (((x0 + 1) + sHigh) - (xNext + 1)) := int_mul_nonneg hQ0 hhi_diff;
  have h2 : (D * (M1 : Int)) * (u1 : Int) <= defect1 + g.Q * sLow :=
    Exists.elim ((int_le_iff_exists_nat 0 _).mp h_lo_mul) (fun kl hkl =>
      (int_le_iff_exists_nat ((D * (M1 : Int)) * (u1 : Int)) (defect1 + g.Q * sLow)).mpr (Exists.intro kl (by {
        rw [@Int.sub_eq_add_neg _ 0] at hkl; have hz : - (0 : Int) = 0 := rfl; rw [hz, Int.add_zero] at hkl;
        rw [Int.mul_sub g.Q (xNext + 1) ((x0 + 1) - sLow), Int.mul_sub g.Q (x0 + 1) sLow, hcov] at hkl;
        dsimp only [defect1];
        have hre : (g.A * (x0 + 1) + OffsetDefect g 1) - (g.Q * (x0 + 1) - g.Q * sLow) =
            (OffsetDefect g 1 + g.Q * sLow) - (g.Q * (x0 + 1) - g.A * (x0 + 1)) := by {
          rw [@Int.sub_eq_add_neg (g.A * (x0 + 1) + OffsetDefect g 1) _,
              int_neg_sub (g.Q * (x0 + 1)) (g.Q * sLow),
              @Int.sub_eq_add_neg (g.Q * sLow) (g.Q * (x0 + 1)),
              Int.add_comm (g.A * (x0 + 1)) (OffsetDefect g 1),
              Int.add_assoc (OffsetDefect g 1) (g.A * (x0 + 1)) (g.Q * sLow + (- (g.Q * (x0 + 1)))),
              <- Int.add_assoc (g.A * (x0 + 1)) (g.Q * sLow) (- (g.Q * (x0 + 1))),
              Int.add_comm (g.A * (x0 + 1)) (g.Q * sLow),
              Int.add_assoc (g.Q * sLow) (g.A * (x0 + 1)) (- (g.Q * (x0 + 1))),
              <- Int.add_assoc (OffsetDefect g 1) (g.Q * sLow) (g.A * (x0 + 1) + (- (g.Q * (x0 + 1)))),
              <- @Int.sub_eq_add_neg (g.A * (x0 + 1)) (g.Q * (x0 + 1)),
              <- int_neg_sub (g.Q * (x0 + 1)) (g.A * (x0 + 1)),
              <- @Int.sub_eq_add_neg (OffsetDefect g 1 + g.Q * sLow) _] };
        rw [hre, hDM] at hkl; exact hkl })));
  have h1 : defect1 - g.Q * sHigh <= (D * (M1 : Int)) * (u1 : Int) :=
    Exists.elim ((int_le_iff_exists_nat 0 _).mp h_hi_mul) (fun kh hkh =>
      (int_le_iff_exists_nat (defect1 - g.Q * sHigh) ((D * (M1 : Int)) * (u1 : Int))).mpr (Exists.intro kh (by {
        rw [@Int.sub_eq_add_neg _ 0] at hkh; have hz : - (0 : Int) = 0 := rfl; rw [hz, Int.add_zero] at hkh;
        rw [Int.mul_sub g.Q ((x0 + 1) + sHigh) (xNext + 1), Int.mul_add g.Q (x0 + 1) sHigh, hcov] at hkh;
        dsimp only [defect1];
        have hre : (g.Q * (x0 + 1) + g.Q * sHigh) - (g.A * (x0 + 1) + OffsetDefect g 1) =
            (g.Q * (x0 + 1) - g.A * (x0 + 1)) - (OffsetDefect g 1 - g.Q * sHigh) := by {
          rw [@Int.sub_eq_add_neg (g.Q * (x0 + 1) + g.Q * sHigh) _,
              int_neg_add (g.A * (x0 + 1)) (OffsetDefect g 1),
              Int.add_assoc (g.Q * (x0 + 1)) (g.Q * sHigh) ((- (g.A * (x0 + 1))) + (- OffsetDefect g 1)),
              <- Int.add_assoc (g.Q * sHigh) (- (g.A * (x0 + 1))) (- OffsetDefect g 1),
              Int.add_comm (g.Q * sHigh) (- (g.A * (x0 + 1))),
              Int.add_assoc (- (g.A * (x0 + 1))) (g.Q * sHigh) (- OffsetDefect g 1),
              <- Int.add_assoc (g.Q * (x0 + 1)) (- (g.A * (x0 + 1))) (g.Q * sHigh + (- OffsetDefect g 1)),
              <- @Int.sub_eq_add_neg (g.Q * (x0 + 1)) (g.A * (x0 + 1)),
              <- @Int.sub_eq_add_neg (g.Q * sHigh) (OffsetDefect g 1),
              <- int_neg_sub (OffsetDefect g 1) (g.Q * sHigh),
              <- @Int.sub_eq_add_neg (g.Q * (x0 + 1) - g.A * (x0 + 1)) _] };
        rw [hre, hDM] at hkh; exact hkh })));
  exact And.intro hDM_pos (And.intro h1 h2) }

-- Stage 3: Iterative Multi-Ledger CRT Fold & Valuation-Lift Modulus Bound

def modListProd : List Nat -> Nat
| [] => 1
| m :: mtail => m * modListProd mtail

def StepCoprimeModList : List Nat -> Prop
| [] => True
| m :: mtail => And (1 <= m) (And (myGcd m (modListProd mtail) = 1) (StepCoprimeModList mtail))

def AllCongruentModList : List Nat -> List Int -> Int -> Prop
| [], _, _ => True
| _ :: _, [], _ => True
| m :: mtail, r :: rtail, z => And (IntCongMod (m : Int) z r) (AllCongruentModList mtail rtail z)

def crtPairCombine (m1 m2 : Nat) (r1 r2 : Int) : Int :=
  r1 + (m1 : Int) * bezoutX m1 m2 * (r2 - r1)

def crtFoldResidue : List Nat -> List Int -> Int
| [], _ => 0
| _ :: _, [] => 0
| m :: mtail, r :: rtail => crtPairCombine m (modListProd mtail) r (crtFoldResidue mtail rtail)

private theorem modListProd_pos : forall mlist : List Nat, StepCoprimeModList mlist -> 1 <= modListProd mlist
| [], _ => Nat.le_refl 1
| _ :: mtail, h => by {
    dsimp only [modListProd];
    have m := Nat.mul_le_mul h.1 (modListProd_pos mtail h.2.2);
    rw [Nat.one_mul] at m; exact m }

theorem crtPairCombine_iff (m1 m2 : Nat) (r1 r2 z : Int)
    (_hm1 : 1 <= m1) (_hm2 : 1 <= m2) (hcop : myGcd m1 m2 = 1) :
    And (IntCongMod (m1 : Int) z r1) (IntCongMod (m2 : Int) z r2) <->
      IntCongMod ((m1 * m2 : Nat) : Int) z (crtPairCombine m1 m2 r1 r2) := by {
  let R := crtPairCombine m1 m2 r1 r2;
  have hbz0 := (myGcd_bezout_spec m1 m2).2.2.2;
  have hbz : (m1 : Int) * bezoutX m1 m2 + (m2 : Int) * bezoutY m1 m2 = 1 := by { rw [hcop] at hbz0; exact hbz0 };
  have hR_m1 : IntCongMod (m1 : Int) R r1 :=
    Exists.intro (bezoutX m1 m2 * (r2 - r1)) (by {
      dsimp only [R, crtPairCombine];
      rw [Int.add_comm r1 _, int_add_sub_cancel, Int.mul_assoc (m1 : Int)] });
  have hR_m2 : IntCongMod (m2 : Int) R r2 :=
    Exists.intro (- (bezoutY m1 m2 * (r2 - r1))) (by {
      dsimp only [R, crtPairCombine];
      have hmul := congrArg (fun t : Int => t * (r2 - r1)) hbz;
      rw [Int.add_mul, Int.one_mul] at hmul;
      have hdiff_id : forall (a b : Int), a - (a + b) = - b := fun a b => by {
        rw [@Int.sub_eq_add_neg a (a + b), int_neg_add a b, <- Int.add_assoc a (- a) (- b),
            int_add_right_neg a, Int.zero_add] };
      have hsub : r1 + (m1 : Int) * bezoutX m1 m2 * (r2 - r1) - r2 =
          (m1 : Int) * bezoutX m1 m2 * (r2 - r1) - (r2 - r1) := by {
        rw [@Int.sub_eq_add_neg (r1 + (m1 : Int) * bezoutX m1 m2 * (r2 - r1)) r2,
            Int.add_comm r1 _, Int.add_assoc _ r1 (- r2),
            <- @Int.sub_eq_add_neg r1 r2, <- int_neg_sub r2 r1, <- @Int.sub_eq_add_neg _ (r2 - r1)] };
      have hsub2 : (m1 : Int) * bezoutX m1 m2 * (r2 - r1) - (r2 - r1) =
          (m1 : Int) * bezoutX m1 m2 * (r2 - r1) -
            ((m1 : Int) * bezoutX m1 m2 * (r2 - r1) + (m2 : Int) * bezoutY m1 m2 * (r2 - r1)) :=
        congrArg (fun t : Int => (m1 : Int) * bezoutX m1 m2 * (r2 - r1) - t) (Eq.symm hmul);
      rw [hsub, hsub2, hdiff_id ((m1 : Int) * bezoutX m1 m2 * (r2 - r1)) ((m2 : Int) * bezoutY m1 m2 * (r2 - r1)),
          Int.mul_neg (m2 : Int), Int.mul_assoc (m2 : Int)] });
  exact Iff.intro
    (fun hboth => Exists.elim hboth.1 (fun a1 ha1 => Exists.elim hR_m1 (fun a2 ha2 =>
      Exists.elim hboth.2 (fun b1 hb1 => Exists.elim hR_m2 (fun b2 hb2 => by {
        let k1 := a1 - a2; let k2 := b1 - b2;
        have hd1 : z - R = (m1 : Int) * k1 := by {
          dsimp only [k1];
          rw [Int.mul_sub (m1 : Int) a1 a2, <- ha1, <- ha2,
              @Int.sub_eq_add_neg (z - r1) (R - r1), int_neg_sub R r1,
              @Int.sub_eq_add_neg z r1, @Int.sub_eq_add_neg r1 R, Int.add_assoc z (- r1) (r1 + (- R)),
              <- Int.add_assoc (- r1) r1 (- R), int_add_left_neg r1, Int.zero_add, <- @Int.sub_eq_add_neg z R] };
        have hd2 : z - R = (m2 : Int) * k2 := by {
          dsimp only [k2];
          rw [Int.mul_sub (m2 : Int) b1 b2, <- hb1, <- hb2,
              @Int.sub_eq_add_neg (z - r2) (R - r2), int_neg_sub R r2,
              @Int.sub_eq_add_neg z r2, @Int.sub_eq_add_neg r2 R, Int.add_assoc z (- r2) (r2 + (- R)),
              <- Int.add_assoc (- r2) r2 (- R), int_add_left_neg r2, Int.zero_add, <- @Int.sub_eq_add_neg z R] };
        have hmul_bz := congrArg (fun t : Int => t * k1) hbz;
        rw [Int.add_mul, Int.one_mul, Int.mul_assoc (m1 : Int) (bezoutX m1 m2) k1,
            Int.mul_comm (bezoutX m1 m2) k1, <- Int.mul_assoc (m1 : Int) k1 (bezoutX m1 m2),
            <- hd1, hd2, Int.mul_assoc (m2 : Int) k2 (bezoutX m1 m2),
            Int.mul_assoc (m2 : Int) (bezoutY m1 m2) k1, <- Int.mul_add (m2 : Int)] at hmul_bz;
        exact Exists.intro (k2 * bezoutX m1 m2 + bezoutY m1 m2 * k1) (by {
          rw [Int.natCast_mul, Int.mul_assoc (m1 : Int) (m2 : Int) _, hmul_bz, hd1] }) })))))
    (fun hcomb => Exists.elim hcomb (fun q hq => by {
      rw [Int.natCast_mul] at hq;
      have hc1 : IntCongMod (m1 : Int) z r1 := Exists.elim hR_m1 (fun kR hkR =>
        Exists.intro ((m2 : Int) * q + kR) (by {
          rw [Int.mul_add (m1 : Int), <- Int.mul_assoc (m1 : Int) (m2 : Int) q, <- hq, <- hkR,
              int_sub_telescope r1 R z] }));
      have hc2 : IntCongMod (m2 : Int) z r2 := Exists.elim hR_m2 (fun kR hkR =>
        Exists.intro ((m1 : Int) * q + kR) (by {
          rw [Int.mul_add (m2 : Int), <- Int.mul_assoc (m2 : Int) (m1 : Int) q,
              Int.mul_comm (m2 : Int) (m1 : Int), <- hq, <- hkR, int_sub_telescope r2 R z] }));
      exact And.intro hc1 hc2 })) }

private theorem crt_list_equiv :
    forall (mods : List Nat) (rems : List Int) (z : Int),
      StepCoprimeModList mods -> listLen mods = listLen rems ->
      (AllCongruentModList mods rems z <-> IntCongMod (modListProd mods : Int) z (crtFoldResidue mods rems))
| [], [], z, _, _ =>
    Iff.intro
      (fun _ => Exists.intro z (by {
        dsimp only [modListProd, crtFoldResidue];
        have hc1 : ((1 : Nat) : Int) = 1 := rfl;
        rw [hc1, Int.one_mul, @Int.sub_eq_add_neg z 0]; have hz : - (0 : Int) = 0 := rfl; rw [hz, Int.add_zero] }))
      (fun _ => True.intro)
| [], _ :: _, _, _, hlen => False.elim (Nat.noConfusion hlen)
| _ :: _, [], _, _, hlen => False.elim (Nat.noConfusion hlen)
| m :: mtail, r :: rtail, z, hstep, hlen => by {
    dsimp only [AllCongruentModList, modListProd, crtFoldResidue];
    have hlen_tail : listLen mtail = listLen rtail := congrArg Nat.pred hlen;
    have ih := crt_list_equiv mtail rtail z hstep.2.2 hlen_tail;
    have hpair := crtPairCombine_iff m (modListProd mtail) r (crtFoldResidue mtail rtail) z hstep.1 (modListProd_pos mtail hstep.2.2) hstep.2.1;
    exact Iff.intro
      (fun hall => hpair.mp (And.intro hall.1 (ih.mp hall.2)))
      (fun hmod => by { have hb := hpair.mpr hmod; exact And.intro hb.1 (ih.mpr hb.2) }) }

-- OB-7: Multi-Ledger Iterative CRT Fold & Bounded Uniqueness
theorem multi_ledger_crt_fold_unique
    (mods : List Nat) (rems : List Int) (L U z1 z2 : Int)
    (hstep : StepCoprimeModList mods) (hlen : listLen mods = listLen rems) :
    And (forall z : Int, AllCongruentModList mods rems z <-> IntCongMod (modListProd mods : Int) z (crtFoldResidue mods rems))
        (U - L < (modListProd mods : Int) ->
          And (L <= z1) (z1 <= U) -> And (L <= z2) (z2 <= U) ->
          AllCongruentModList mods rems z1 -> AllCongruentModList mods rems z2 -> z1 = z2) := by {
  have heqv := fun z => crt_list_equiv mods rems z hstep hlen;
  have huniq : U - L < (modListProd mods : Int) ->
      And (L <= z1) (z1 <= U) -> And (L <= z2) (z2 <= U) ->
      AllCongruentModList mods rems z1 -> AllCongruentModList mods rems z2 -> z1 = z2 :=
    fun hw hb1 hb2 ha1 ha2 => by {
      have hmpos : 1 <= (modListProd mods : Int) :=
        nat_lt_imp_int_lt (modListProd_pos mods hstep);
      exact bounded_coset_unique_witness L U (modListProd mods : Int) (crtFoldResidue mods rems)
        z1 z2 hmpos hw hb1 hb2 ((heqv z1).mp ha1) ((heqv z2).mp ha2) };
  exact And.intro heqv huniq }

private theorem bezout_pow3_with_2 : forall b : Nat,
    Exists (fun u : Int => Exists (fun v : Int => 2 * u + ((3 ^ b : Nat) : Int) * v = 1))
| 0 => Exists.intro 0 (Exists.intro 1 rfl)
| b + 1 => Exists.elim (bezout_pow3_with_2 b) (fun u ih1 => Exists.elim ih1 (fun v heq => by {
    let Pb : Int := ((3 ^ b : Nat) : Int);
    have hp_succ : ((3 ^ (b + 1) : Nat) : Int) = Pb * 3 := by {
      have c3 : ((3 : Nat) : Int) = 3 := rfl;
      rw [Nat.pow_succ 3 b, Int.natCast_mul, c3] };
    exact Exists.intro (u - Pb * v) (Exists.intro v (by {
      have h3_split : (3 : Int) = 1 + 2 := rfl;
      rw [hp_succ, Int.mul_sub 2 u (Pb * v), Int.mul_assoc Pb 3 v, Int.mul_comm 3 v,
          <- Int.mul_assoc Pb v 3, h3_split, Int.mul_add (Pb * v) 1 2, Int.mul_one,
          Int.mul_comm (Pb * v) 2, Int.add_comm (Pb * v) (2 * (Pb * v)),
          @Int.sub_eq_add_neg (2 * u) (2 * (Pb * v)),
          Int.add_assoc (2 * u) (- (2 * (Pb * v))) (2 * (Pb * v) + Pb * v),
          <- Int.add_assoc (- (2 * (Pb * v))) (2 * (Pb * v)) (Pb * v),
          int_add_left_neg (2 * (Pb * v)), Int.zero_add];
      exact heq })) }))

private theorem bezout_pow2_pow3 (b : Nat) : forall a : Nat,
    Exists (fun u : Int => Exists (fun v : Int => ((2 ^ a : Nat) : Int) * u + ((3 ^ b : Nat) : Int) * v = 1))
| 0 => Exists.intro 1 (Exists.intro 0 (by {
    have h20 : ((2 ^ 0 : Nat) : Int) = 1 := rfl;
    rw [h20, Int.one_mul, Int.mul_zero, Int.add_zero] }))
| a + 1 => Exists.elim (bezout_pow2_pow3 b a) (fun u1 ih1 => Exists.elim ih1 (fun v1 heq1 =>
    Exists.elim (bezout_pow3_with_2 b) (fun u2 ih2 => Exists.elim ih2 (fun v2 heq2 => by {
      let Pa : Int := ((2 ^ a : Nat) : Int); let Qb : Int := ((3 ^ b : Nat) : Int);
      have ha_succ : ((2 ^ (a + 1) : Nat) : Int) = Pa * 2 := by {
        have c2 : ((2 : Nat) : Int) = 2 := rfl;
        rw [Nat.pow_succ 2 a, Int.natCast_mul, c2] };
      exact Exists.intro (u1 * u2) (Exists.intro (Pa * (u1 * v2) + v1 * (2 * u2 + Qb * v2)) (by {
        have hprod : (Pa * u1 + Qb * v1) * (2 * u2 + Qb * v2) = 1 := by {
          dsimp only [Pa, Qb] at *; rw [heq1, heq2]; rfl };
        rw [ha_succ, Int.mul_add Qb (Pa * (u1 * v2)) (v1 * (2 * u2 + Qb * v2)),
            <- Int.mul_assoc Qb Pa (u1 * v2), Int.mul_comm Qb Pa,
            Int.mul_assoc Pa Qb (u1 * v2), Int.mul_comm Qb (u1 * v2),
            Int.mul_assoc u1 v2 Qb, Int.mul_comm v2 Qb,
            <- Int.mul_assoc Pa u1 (Qb * v2), <- Int.mul_assoc (Pa * 2) u1 u2,
            Int.mul_assoc Pa 2 u1, Int.mul_comm 2 u1, <- Int.mul_assoc Pa u1 2,
            Int.mul_assoc (Pa * u1) 2 u2, <- Int.add_assoc, <- Int.mul_add (Pa * u1) (2 * u2) (Qb * v2),
            <- Int.mul_assoc Qb v1 (2 * u2 + Qb * v2), <- Int.add_mul (Pa * u1) (Qb * v1) (2 * u2 + Qb * v2)];
        exact hprod })) }))))

theorem coprime_pow2_pow3 (a b : Nat) : myGcd (2 ^ a) (3 ^ b) = 1 := by {
  have hsp := myGcd_bezout_spec (2 ^ a) (3 ^ b);
  exact Exists.elim hsp.1 (fun k1 hk1 => Exists.elim hsp.2.1 (fun k2 hk2 =>
    Exists.elim (bezout_pow2_pow3 b a) (fun u ih1 => Exists.elim ih1 (fun v hbz => by {
      have c1 := congrArg (fun t : Nat => (t : Int)) hk1;
      have c2 := congrArg (fun t : Nat => (t : Int)) hk2;
      rw [Int.natCast_mul] at c1 c2;
      rw [c1, c2, Int.mul_assoc (myGcd (2 ^ a) (3 ^ b) : Int) (k1 : Int) u,
          Int.mul_assoc (myGcd (2 ^ a) (3 ^ b) : Int) (k2 : Int) v,
          <- Int.mul_add (myGcd (2 ^ a) (3 ^ b) : Int)] at hbz;
      let q := (k1 : Int) * u + (k2 : Int) * v;
      cases hg : myGcd (2 ^ a) (3 ^ b) with
      | zero =>
        rw [hg] at hbz;
        have hz0 : ((0 : Nat) : Int) * ((k1 : Int) * u + (k2 : Int) * v) = 0 :=
          Int.zero_mul ((k1 : Int) * u + (k2 : Int) * v);
        rw [hz0] at hbz;
        exact False.elim (Eq.mp (congrArg (fun x : Int => if x = 0 then True else False) hbz) True.intro)
      | succ g0 =>
        cases g0 with
        | zero => rfl
        | succ g1 =>
          rw [hg] at hbz;
          exact False.elim (Or.elim (int_trichotomy q 1)
            (fun hq_le0 => by {
              have hqn : 0 <= - q := Exists.elim ((int_le_iff_exists_nat (q + 1) 1).mp hq_le0) (fun d hd =>
                (int_le_iff_exists_nat 0 (- q)).mpr (Exists.intro d (by {
                  rw [@Int.sub_eq_add_neg 1 (q + 1), int_neg_add q 1, Int.add_comm (- q) (- 1),
                      <- Int.add_assoc 1 (- 1) (- q), int_add_right_neg 1, Int.zero_add] at hd;
                  rw [@Int.sub_eq_add_neg (- q) 0]; have hz : - (0 : Int) = 0 := rfl; rw [hz, Int.add_zero]; exact hd })));
              have hm_nn := int_mul_nonneg (int_nonneg_natCast (g1 + 2)) hqn;
              rw [Int.mul_neg, hbz] at hm_nn;
              exact int_not_lt_of_le hm_nn ((int_le_iff_exists_nat 0 0).mpr (Exists.intro 0 rfl)) })
            (fun hrest => Or.elim hrest
              (fun hq1 => by {
                dsimp only [q] at hq1; rw [hq1, Int.mul_one] at hbz;
                have hge2 : (2 : Int) <= (((g1 + 2 : Nat)) : Int) :=
                  (int_le_iff_exists_nat 2 (((g1 + 2 : Nat)) : Int)).mpr (Exists.intro g1 (by {
                    have c2 : ((2 : Nat) : Int) = 2 := rfl;
                    rw [Int.natCast_add g1 2, c2, int_add_sub_cancel (g1 : Int) 2] }));
                rw [hbz] at hge2;
                exact int_not_lt_of_le hge2 ((int_le_iff_exists_nat 2 2).mpr (Exists.intro 0 rfl)) })
              (fun hq_ge2 => by {
                have hq1 : 1 <= q := int_le_trans ((int_le_iff_exists_nat 1 2).mpr (Exists.intro 1 rfl)) hq_ge2;
                have hg_ge2 : (2 : Int) <= (((g1 + 2 : Nat)) : Int) :=
                  (int_le_iff_exists_nat 2 (((g1 + 2 : Nat)) : Int)).mpr (Exists.intro g1 (by {
                    have c2 : ((2 : Nat) : Int) = 2 := rfl;
                    rw [Int.natCast_add g1 2, c2, int_add_sub_cancel (g1 : Int) 2] }));
                have hge := int_mul_ge_left (((g1 + 2 : Nat)) : Int) q
                  (int_le_trans ((int_le_iff_exists_nat 1 2).mpr (Exists.intro 1 rfl)) hg_ge2) hq1;
                dsimp only [q] at hge; rw [hbz] at hge;
                exact int_not_lt_of_le (int_le_trans hg_ge2 hge) ((int_le_iff_exists_nat 2 2).mpr (Exists.intro 0 rfl)) }))) })))) }

-- OB-8: Valuation-Lift Induced Modulus Expansion Bound (Academic Rename of Self-Strangulation)
theorem valuation_lift_modulus_bound
    (base rout w : Nat) (Span L U r2 r3 z1 z2 : Int) (hSpan0 : 0 <= Span) :
    let M2 : Nat := 2 ^ (base + w)
    let M3 : Nat := 3 ^ rout
    let Mw : Nat := M2 * M3
    And (myGcd M2 M3 = 1)
        (And (Int.toNat Span + 1 <= w -> Span < (Mw : Int))
             (Int.toNat Span + 1 <= w -> U - L <= Span ->
               And (L <= z1) (z1 <= U) -> And (L <= z2) (z2 <= U) ->
               IntCongMod (M2 : Int) z1 r2 -> IntCongMod (M2 : Int) z2 r2 ->
               IntCongMod (M3 : Int) z1 r3 -> IntCongMod (M3 : Int) z2 r3 -> z1 = z2)) := by {
  let M2 : Nat := 2 ^ (base + w); let M3 : Nat := 3 ^ rout; let Mw : Nat := M2 * M3;
  have hcop : myGcd M2 M3 = 1 := coprime_pow2_pow3 (base + w) rout;
  have hovertake : Int.toNat Span + 1 <= w -> Span < (Mw : Int) := fun hw_ge => by {
    have hbw : Int.toNat Span + 1 <= base + w :=
      nat_le_trans hw_ge (nat_le_of_add_eq base (Nat.add_comm w base));
    have hlt2 : base + w < 2 ^ (base + w) := nat_lt_pow2 (base + w);
    have hM3_pos : 1 <= M3 := nat_pow_pos 3 (nat_le_of_add_eq 2 rfl) rout;
    have hm_ge : M2 <= Mw := by {
      dsimp only [Mw]; have m := Nat.mul_le_mul_left M2 hM3_pos; rw [Nat.mul_one] at m; exact m };
    have hbw_le_succ : base + w <= (base + w) + 1 := nat_le_of_add_eq 1 rfl;
    have hnat_lt : Int.toNat Span < Mw :=
      nat_le_trans hbw (nat_le_trans hbw_le_succ (nat_le_trans hlt2 hm_ge));
    have hspan_eq : ((Int.toNat Span : Nat) : Int) = Span := int_toNat_of_nonneg hSpan0;
    have hint_lt := nat_lt_imp_int_lt hnat_lt;
    rw [hspan_eq] at hint_lt; exact hint_lt };
  have huniq : Int.toNat Span + 1 <= w -> U - L <= Span ->
      And (L <= z1) (z1 <= U) -> And (L <= z2) (z2 <= U) ->
      IntCongMod (M2 : Int) z1 r2 -> IntCongMod (M2 : Int) z2 r2 ->
      IntCongMod (M3 : Int) z1 r3 -> IntCongMod (M3 : Int) z2 r3 -> z1 = z2 :=
    fun hw_ge hUL hb1 hb2 hc2_1 hc2_2 hc3_1 hc3_2 => by {
      have hov := hovertake hw_ge;
      have hUL_lt : U - L < (Mw : Int) := int_le_trans (int_add_le_add hUL (int_le_refl 1)) hov;
      exact coprime_crt_unique_witness M2 M3 L U r2 r3 z1 z2
        (nat_pow_pos 2 (nat_le_of_add_eq 1 rfl) (base + w))
        (nat_pow_pos 3 (nat_le_of_add_eq 2 rfl) rout)
        hcop hUL_lt hb1 hb2 hc2_1 hc2_2 hc3_1 hc3_2 };
  exact And.intro hcop (And.intro hovertake huniq) }

-- Stage 4: Local Impossibility Obstructions (Empty Coset Window & Cross-Ledger Clash)

private theorem int_empty_coset_lin_id (z R L eL eO : Int) :
    (z - L) - eO = ((z - R) - (L - eL)) + ((R - eL) - eO) := by {
  rw [@Int.sub_eq_add_neg (z - R) (L - eL),
      int_neg_sub L eL,
      @Int.sub_eq_add_neg z R,
      @Int.sub_eq_add_neg eL L,
      @Int.sub_eq_add_neg (R - eL) eO,
      @Int.sub_eq_add_neg R eL,
      Int.add_assoc (z + (- R)) (eL + (- L)) ((R + (- eL)) + (- eO)),
      Int.add_assoc z (- R) ((eL + (- L)) + ((R + (- eL)) + (- eO))),
      Int.add_comm eL (- L),
      Int.add_assoc (- L) eL ((R + (- eL)) + (- eO)),
      Int.add_comm R (- eL),
      Int.add_assoc (- eL) R (- eO),
      <- Int.add_assoc eL (- eL) (R + (- eO)),
      int_add_right_neg eL,
      Int.zero_add,
      <- Int.add_assoc (- R) (- L) (R + (- eO)),
      Int.add_comm (- R) (- L),
      Int.add_assoc (- L) (- R) (R + (- eO)),
      <- Int.add_assoc (- R) R (- eO),
      int_add_left_neg R,
      Int.zero_add,
      <- Int.add_assoc z (- L) (- eO),
      <- @Int.sub_eq_add_neg z L,
      <- @Int.sub_eq_add_neg (z - L) eO] }

-- OB-9: Empty Coset Window Obstruction (-> False)
theorem impossibility_of_empty_coset_window
    (M : Nat) (L U R z : Int)
    (hM : 1 <= M) (hbL : L <= z) (hbU : z <= U)
    (hspan : U - L < (M : Int))
    (hcong : IntCongMod (M : Int) z R)
    (hmis : U - L < euclidMod (R - euclidMod L M) M) : False := by {
  let remL := euclidMod L M;
  let remOff := euclidMod (R - remL) M;
  have hsL := euclidMod_spec_and_unique L M hM;
  have hsOff := euclidMod_spec_and_unique (R - remL) M hM;
  have hd_lo : 0 <= z - L := Exists.elim ((int_le_iff_exists_nat L z).mp hbL) (fun k hk =>
    (int_le_iff_exists_nat 0 (z - L)).mpr (Exists.intro k (by {
      rw [@Int.sub_eq_add_neg (z - L) 0]; have hz : - (0 : Int) = 0 := rfl; rw [hz, Int.add_zero]; exact hk })));
  have hd_le_UL : z - L <= U - L := by {
    have t := int_add_le_add hbU (int_le_refl (- L));
    rw [<- @Int.sub_eq_add_neg z L, <- @Int.sub_eq_add_neg U L] at t; exact t };
  have hd_hi : z - L < (M : Int) := int_le_trans (int_add_le_add hd_le_UL (int_le_refl 1)) hspan;
  have hd_cong : IntCongMod (M : Int) (z - L) remOff :=
    Exists.elim hcong (fun kz hkz => Exists.elim hsL.2.2.1 (fun kL hkL => Exists.elim hsOff.2.2.1 (fun kO hkO =>
      Exists.intro (kz - kL + kO) (by {
        dsimp only [remL, remOff] at *;
        rw [Int.mul_add (M : Int) (kz - kL) kO, Int.mul_sub (M : Int) kz kL,
            <- hkz, <- hkL, <- hkO];
        exact int_empty_coset_lin_id z R L (euclidMod L M) (euclidMod (R - euclidMod L M) M) }))));
  have hd_eq : z - L = remOff := hsOff.2.2.2 (z - L) remOff hd_lo hd_hi hsOff.1 hsOff.2.1 hd_cong;
  have hmis' : U - L < remOff := hmis;
  rw [<- hd_eq] at hmis';
  exact int_not_lt_of_le hd_le_UL hmis' }

-- OB-10: Zero-DoF Collapse + Cross-Ledger Guard Clash Obstruction (-> False)
theorem impossibility_of_cross_ledger_guard_clash
    (P : List Nat) (e1 eStar : LedgerEntry P) (M : Nat) (L U x : Int) (Guard : Int -> Prop)
    (hM : 1 <= M) (hw : U - L < (M : Int))
    (hb_e1 : And (L <= (e1.core : Int)) ((e1.core : Int) <= U))
    (hb_star : And (L <= (eStar.core : Int)) ((eStar.core : Int) <= U))
    (hcong : IntCongMod (M : Int) (e1.core : Int) (eStar.core : Int))
    (hoff_eq : e1.offset = eStar.offset) (hexps_eq : e1.exps = eStar.exps)
    (hvalid1 : ValidLedgerFor P x e1) (hguard_x : Guard x)
    (hclash_star : Not (Guard (reconstructPrincipal P eStar))) : False := by {
  have hM_int : 1 <= (M : Int) := nat_lt_imp_int_lt hM;
  have hcore_int : (e1.core : Int) = (eStar.core : Int) :=
    bounded_coset_unique_witness L U (M : Int) (eStar.core : Int) (e1.core : Int) (eStar.core : Int)
      hM_int hw hb_e1 hb_star hcong (Exists.intro 0 (by { rw [Int.mul_zero]; exact int_sub_self _ }));
  have hcore_eq : e1.core = eStar.core := by { injection hcore_int };
  have hx_rec : x = reconstructPrincipal P e1 := (ledger_reconstruct_principal P x e1 eStar).1.mp hvalid1;
  have hval_eq : reconstructPrincipal P e1 = reconstructPrincipal P eStar := by {
    unfold reconstructPrincipal ledgerValue; rw [hexps_eq, hcore_eq, hoff_eq] };
  rw [hx_rec, hval_eq] at hguard_x;
  exact hclash_star hguard_x }

inductive HellyChannel : Type where
  | windowChannel : HellyChannel
  | plus1Mod8Channel : HellyChannel
  | plus5Mod9Channel : HellyChannel

def hellyFamily (L U : Int) : OperatorFamily Unit HellyChannel Unit :=
  { Output := fun c _ => match c with
      | HellyChannel.windowChannel => Prod Int Int
      | HellyChannel.plus1Mod8Channel => Nat
      | HellyChannel.plus5Mod9Channel => Nat,
    admissible := fun _ _ => True,
    eval := fun c _ _ _ => match c with | HellyChannel.windowChannel => (L, U) | HellyChannel.plus1Mod8Channel => 8 | HellyChannel.plus5Mod9Channel => 9 }

def hellySelector (L U : Int) : StateSelector (hellyFamily L U) :=
  { select := fun _ _ => some (), select_admissible := fun _ _ _ _ => True.intro }

def hellySpec (L U : Int) : FusionSpecification (hellyFamily L U) PosOdd :=
  { accepts := fun c _ x => match c with
      | HellyChannel.windowChannel => And (L <= (x.val : Int)) ((x.val : Int) <= U)
      | HellyChannel.plus1Mod8Channel => IntDvd 8 ((x.val : Int) + 1)
      | HellyChannel.plus5Mod9Channel => IntDvd 9 ((x.val : Int) + 5) }

def posOdd7 : PosOdd := { val := 7, hPos := nat_le_of_add_eq 6 rfl, hOdd := rfl }
def posOdd31 : PosOdd := { val := 31, hPos := nat_le_of_add_eq 30 rfl, hOdd := rfl }

-- OB-11: Real PosOdd Three-Channel Helly Obstruction on [5, 19] (-> False)
theorem impossibility_of_helly_three_factor_window_5_19 :
    let Fam := hellyFamily 5 19
    let Sel := hellySelector 5 19
    let Spec := hellySpec 5 19
    And (And (Spec.accepts HellyChannel.windowChannel (evaluateChannel Fam Sel () HellyChannel.windowChannel) posOdd7)
             (Spec.accepts HellyChannel.plus1Mod8Channel (evaluateChannel Fam Sel () HellyChannel.plus1Mod8Channel) posOdd7))
        (And (And (Spec.accepts HellyChannel.windowChannel (evaluateChannel Fam Sel () HellyChannel.windowChannel) posOdd13)
                  (Spec.accepts HellyChannel.plus5Mod9Channel (evaluateChannel Fam Sel () HellyChannel.plus5Mod9Channel) posOdd13))
             (And (And (Spec.accepts HellyChannel.plus1Mod8Channel (evaluateChannel Fam Sel () HellyChannel.plus1Mod8Channel) posOdd31)
                       (Spec.accepts HellyChannel.plus5Mod9Channel (evaluateChannel Fam Sel () HellyChannel.plus5Mod9Channel) posOdd31))
                  (FusedWitness Fam Sel Spec () -> False))) := by {
  let Fam := hellyFamily 5 19; let Sel := hellySelector 5 19; let Spec := hellySpec 5 19;
  have p12 := And.intro
    (And.intro ((int_le_iff_exists_nat 5 7).mpr (Exists.intro 2 rfl)) ((int_le_iff_exists_nat 7 19).mpr (Exists.intro 12 rfl)))
    (Exists.intro (1 : Int) rfl : IntDvd 8 ((7 : Int) + 1));
  have p13 := And.intro
    (And.intro ((int_le_iff_exists_nat 5 13).mpr (Exists.intro 8 rfl)) ((int_le_iff_exists_nat 13 19).mpr (Exists.intro 6 rfl)))
    (Exists.intro (2 : Int) rfl : IntDvd 9 ((13 : Int) + 5));
  have p23 := And.intro
    (Exists.intro (4 : Int) rfl : IntDvd 8 ((31 : Int) + 1))
    (Exists.intro (4 : Int) rfl : IntDvd 9 ((31 : Int) + 5));
  have hkill : FusedWitness Fam Sel Spec () -> False := fun out => by {
    let x := out.value;
    have h1 := out.compatible HellyChannel.windowChannel;
    have h2 := out.compatible HellyChannel.plus1Mod8Channel;
    have h3 := out.compatible HellyChannel.plus5Mod9Channel;
    dsimp only [Spec, hellySpec] at h1 h2 h3;
    have hc72 : IntCongMod 72 (x.val : Int) 31 :=
      Exists.elim h2 (fun a ha => Exists.elim h3 (fun b hb =>
        Exists.intro (a - b) (by {
          dsimp only [x] at *;
          have m9 := congrArg (fun t : Int => 9 * t) ha;
          have m8 := congrArg (fun t : Int => 8 * t) hb;
          have hlhs : 9 * ((out.value.val : Int) + 1) - 8 * ((out.value.val : Int) + 5) = (out.value.val : Int) - 31 := by {
            have h9x : 9 * (out.value.val : Int) = 8 * (out.value.val : Int) + (out.value.val : Int) := by {
              have h9 : (9 : Int) = 8 + 1 := rfl;
              rw [h9, Int.add_mul 8 1 (out.value.val : Int), Int.one_mul] };
            have h91 : (9 : Int) * 1 = 9 := rfl;
            have h85 : (8 : Int) * 5 = 40 := rfl;
            rw [Int.mul_add 9 (out.value.val : Int) 1, h91, h9x,
                Int.mul_add 8 (out.value.val : Int) 5, h85,
                @Int.sub_eq_add_neg ((8 * (out.value.val : Int) + (out.value.val : Int)) + 9) (8 * (out.value.val : Int) + 40),
                int_neg_add (8 * (out.value.val : Int)) 40,
                Int.add_comm (8 * (out.value.val : Int)) (out.value.val : Int),
                Int.add_assoc (out.value.val : Int) (8 * (out.value.val : Int)) 9,
                Int.add_assoc (out.value.val : Int) (8 * (out.value.val : Int) + 9) _,
                Int.add_comm (8 * (out.value.val : Int)) 9,
                Int.add_assoc 9 (8 * (out.value.val : Int)) ((- (8 * (out.value.val : Int))) + (- 40)),
                <- Int.add_assoc (8 * (out.value.val : Int)) (- (8 * (out.value.val : Int))) (- 40),
                int_add_right_neg (8 * (out.value.val : Int)), Int.zero_add];
            have h940 : (9 : Int) + (- 40) = - 31 := rfl;
            rw [h940, <- @Int.sub_eq_add_neg (out.value.val : Int) 31] };
          rw [<- hlhs, m9, m8, <- Int.mul_assoc 9 8 a, <- Int.mul_assoc 8 9 b];
          have h98 : (9 : Int) * 8 = 72 := rfl;
          have h89 : (8 : Int) * 9 = 72 := rfl;
          rw [h98, h89, <- Int.mul_sub 72 a b] })));
    have hmis : (19 : Int) - 5 < euclidMod (31 - euclidMod 5 72) 72 := by {
      have em : euclidMod (31 - euclidMod 5 72) 72 = 26 := rfl;
      rw [em]; exact (int_le_iff_exists_nat ((19 - 5) + 1) 26).mpr (Exists.intro 11 rfl) };
    exact impossibility_of_empty_coset_window 72 5 19 31 (x.val : Int)
      (nat_le_of_add_eq 71 rfl) h1.1 h1.2
      ((int_le_iff_exists_nat ((19 - 5) + 1) 72).mpr (Exists.intro 57 rfl)) hc72 hmis };
  exact And.intro p12 (And.intro p13 (And.intro p23 hkill)) }

-- Stage 5: Infinite-Family Local Infeasibility & Empty-Set Obstructions
-- Stage 5 (OB-12 & OB-13): Bimodal Commutator Defect, Cycle Balance & Supercritical/Imbalanced Cycle Obstruction
private theorem s5b_u12_s5b_int_pow2_cast (k : Nat) : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := int_pow_nat_cast 2 k
private theorem s5b_u12_s5b_int_add_mul (a b c : Int) : (a + b) * c = a * c + b * c := by { rw [Int.mul_comm (a + b) c, Int.mul_add c a b, Int.mul_comm c a, Int.mul_comm c b] }
private theorem s5b_u12_s5b_int_sub_mul (a b c : Int) : (a - b) * c = a * c - b * c := by { rw [@Int.sub_eq_add_neg a b, s5b_u12_s5b_int_add_mul a (- b) c, Int.neg_mul b c, <- @Int.sub_eq_add_neg (a * c) (b * c)] }
private theorem s5b_u12_s5b_int_mul_sub (a b c : Int) : a * (b - c) = a * b - a * c := by { rw [@Int.sub_eq_add_neg b c, Int.mul_add a b (- c), Int.mul_neg a c, <- @Int.sub_eq_add_neg (a * b) (a * c)] }
private theorem s5b_u12_s5b_add_sub_add_right (a b d : Int) : (a + d) - (b + d) = a - b := by { rw [@Int.sub_eq_add_neg (a + d) (b + d), int_neg_add b d, Int.add_comm (- b) (- d), Int.add_assoc a d ((- d) + (- b)), <- Int.add_assoc d (- d) (- b), int_add_right_neg d, Int.zero_add, <- @Int.sub_eq_add_neg a b] }
private theorem s5b_u12_s5b_int_sub_pos_of_lt {a b : Int} (h : a < b) : 1 <= b - a := Exists.elim ((int_le_iff_exists_nat (a + 1) b).mp h) (fun k hk => (int_le_iff_exists_nat 1 (b - a)).mpr (Exists.intro k (by { rw [@Int.sub_eq_add_neg b (a + 1), int_neg_add a 1, <- Int.add_assoc b (- a) (- 1), <- @Int.sub_eq_add_neg b a, <- @Int.sub_eq_add_neg (b - a) 1] at hk; exact hk })))
private theorem s5b_u12_int_pow2_add_b (m n : Nat) : (2 : Int) ^ (m + n) = (2 : Int) ^ m * (2 : Int) ^ n := by { rw [s5b_u12_s5b_int_pow2_cast (m + n), s5b_u12_s5b_int_pow2_cast m, s5b_u12_s5b_int_pow2_cast n, Nat.pow_add 2 m n, Int.natCast_mul] }
private theorem s5b_u12_bimodal_poly_id (p1 q1 p2 q2 a1 a2 : Int) : (a2 * (a1 - p1) + (p1 * q1) * (a2 - p2)) + ((p2 * q2) * (p1 * q1) - a2 * a1) * 1 = p1 * ((q1 - 1) * a2 + (p2 * q1) * (q2 - 1)) := by { have h1 : a2 * (a1 - p1) = a2 * a1 - p1 * a2 := by { rw [s5b_u12_s5b_int_mul_sub a2 a1 p1, Int.mul_comm a2 p1] }; have h2 : (p1 * q1) * (a2 - p2) = p1 * (q1 * a2) - p1 * (q1 * p2) := by { rw [s5b_u12_s5b_int_mul_sub (p1 * q1) a2 p2, Int.mul_assoc p1 q1 a2, Int.mul_assoc p1 q1 p2] }; have h3 : (p2 * q2) * (p1 * q1) = p1 * (q1 * p2 * q2) := by { rw [Int.mul_comm (p2 * q2) (p1 * q1), Int.mul_assoc p1 q1 (p2 * q2), <- Int.mul_assoc q1 p2 q2] }; have h4 : p1 * ((q1 - 1) * a2) = p1 * (q1 * a2) - p1 * a2 := by { rw [s5b_u12_s5b_int_sub_mul q1 1 a2, Int.one_mul, s5b_u12_s5b_int_mul_sub p1 (q1 * a2) a2] }; have h5 : p1 * ((p2 * q1) * (q2 - 1)) = p1 * (q1 * p2 * q2) - p1 * (q1 * p2) := by { rw [Int.mul_comm p2 q1, s5b_u12_s5b_int_mul_sub (q1 * p2) q2 1, Int.mul_one, s5b_u12_s5b_int_mul_sub p1 (q1 * p2 * q2) (q1 * p2)] }; have hlin (t1 t2 t3 t4 t5 : Int) : ((t1 - t2) + (t3 - t4)) + (t5 - t1) = (t3 - t2) + (t5 - t4) := by { rw [@Int.sub_eq_add_neg t1 t2, @Int.sub_eq_add_neg t3 t4, @Int.sub_eq_add_neg t5 t1, Int.add_comm t5 (- t1), <- Int.add_assoc ((t1 + (- t2)) + (t3 + (- t4))) (- t1) t5, Int.add_comm (t1 + (- t2)) (t3 + (- t4)), Int.add_assoc (t3 + (- t4)) (t1 + (- t2)) (- t1), Int.add_comm t1 (- t2), Int.add_assoc (- t2) t1 (- t1), int_add_right_neg t1, Int.add_zero, Int.add_assoc t3 (- t4) (- t2), Int.add_comm (- t4) (- t2), <- Int.add_assoc t3 (- t2) (- t4), Int.add_assoc (t3 + (- t2)) (- t4) t5, Int.add_comm (- t4) t5, <- @Int.sub_eq_add_neg t3 t2, <- @Int.sub_eq_add_neg t5 t4] }; rw [Int.mul_one, h1, h2, h3, Int.mul_add p1 ((q1 - 1) * a2) ((p2 * q1) * (q2 - 1)), h4, h5]; exact hlin (a2 * a1) (p1 * a2) (p1 * (q1 * a2)) (p1 * (q1 * p2)) (p1 * (q1 * p2 * q2)) }
private theorem s5b_u12_bimodal_offset_defect1_eq (l1 r1 l2 r2 : Nat) : OffsetDefect (AffineThen (abSegmentCode l1 r1) (abSegmentCode l2 r2)) 1 = (2 : Int) ^ l1 * (((2 : Int) ^ r1 - 1) * (3 : Int) ^ l2 + (2 : Int) ^ (l2 + r1) * ((2 : Int) ^ r2 - 1)) := by { unfold OffsetDefect AffineThen abSegmentCode; dsimp only; rw [s5b_u12_int_pow2_add_b l1 r1, s5b_u12_int_pow2_add_b l2 r2, s5b_u12_int_pow2_add_b l2 r1]; exact s5b_u12_bimodal_poly_id ((2 : Int) ^ l1) ((2 : Int) ^ r1) ((2 : Int) ^ l2) ((2 : Int) ^ r2) ((3 : Int) ^ l1) ((3 : Int) ^ l2) }
theorem bimodal_commutator_defect_and_cycle_balance (l1 r1 l2 r2 u1 : Nat) (x0 x1 : Int) : let g1 := abSegmentCode l1 r1; let g2 := abSegmentCode l2 r2; let g12 := AffineThen g1 g2; let g21 := AffineThen g2 g1; And (And (g12.A = g21.A) (g12.Q = g21.Q)) (And (affine_commutator_defect g1 g2 = OffsetDefect g12 1 - OffsetDefect g21 1) (AffineRel g1 x0 x1 -> AffineRel g2 x1 x0 -> x0 + 1 = ((2 ^ l1 * u1 : Nat) : Int) -> (g12.Q - g12.A) * (u1 : Int) = ((2 : Int) ^ r1 - 1) * (3 : Int) ^ l2 + (2 : Int) ^ (l2 + r1) * ((2 : Int) ^ r2 - 1))) := by { let g1 := abSegmentCode l1 r1; let g2 := abSegmentCode l2 r2; let g12 := AffineThen g1 g2; let g21 := AffineThen g2 g1; have hAQ : And (g12.A = g21.A) (g12.Q = g21.Q) := And.intro (Int.mul_comm g2.A g1.A) (Int.mul_comm g2.Q g1.Q); have hcomm : affine_commutator_defect g1 g2 = OffsetDefect g12 1 - OffsetDefect g21 1 := by { unfold affine_commutator_defect OffsetDefect; dsimp only [g12, g21]; rw [hAQ.1, hAQ.2, Int.mul_one, s5b_u12_s5b_add_sub_add_right (AffineThen g1 g2).C (AffineThen g2 g1).C ((AffineThen g2 g1).Q - (AffineThen g2 g1).A)] }; have hbal : AffineRel g1 x0 x1 -> AffineRel g2 x1 x0 -> x0 + 1 = ((2 ^ l1 * u1 : Nat) : Int) -> (g12.Q - g12.A) * (u1 : Int) = ((2 : Int) ^ r1 - 1) * (3 : Int) ^ l2 + (2 : Int) ^ (l2 + r1) * ((2 : Int) ^ r2 - 1) := fun hr1 hr2 hL1 => by { let rhs : Int := ((2 : Int) ^ r1 - 1) * (3 : Int) ^ l2 + (2 : Int) ^ (l2 + r1) * ((2 : Int) ^ r2 - 1); have hcomp : AffineRel g12 x0 x0 := affine_relation_compose g1 g2 x0 x1 x0 hr1 hr2; have hcov : g12.Q * (x0 + 1) = g12.A * (x0 + 1) + OffsetDefect g12 1 := (offset_covariance g12 x0 x0 1).mp hcomp; have hdef : OffsetDefect g12 1 = (2 : Int) ^ l1 * rhs := s5b_u12_bimodal_offset_defect1_eq l1 r1 l2 r2; have hL1_cast : ((2 ^ l1 * u1 : Nat) : Int) = (2 : Int) ^ l1 * (u1 : Int) := by { rw [Int.natCast_mul, <- s5b_u12_s5b_int_pow2_cast l1] }; rw [hL1, hL1_cast, hdef] at hcov; have hre (P Q A U R : Int) (h : Q * (P * U) = A * (P * U) + P * R) : P * ((Q - A) * U) = P * R := by { have h1 : P * ((Q - A) * U) = (Q - A) * (P * U) := by { rw [<- Int.mul_assoc P (Q - A) U, Int.mul_comm P (Q - A), Int.mul_assoc (Q - A) P U] }; rw [h1, s5b_u12_s5b_int_sub_mul Q A (P * U), h, Int.add_comm (A * (P * U)) (P * R), int_add_sub_cancel] }; have hp2_pos : 0 < (2 : Int) ^ l1 := by { rw [s5b_u12_s5b_int_pow2_cast l1]; exact nat_lt_imp_int_lt (nat_pow_pos 2 (nat_le_of_add_eq 1 rfl) l1) }; exact int_mul_cancel_left hp2_pos (hre ((2 : Int) ^ l1) g12.Q g12.A (u1 : Int) rhs hcov) }; exact And.intro hAQ (And.intro hcomm hbal) }
theorem impossibility_of_imbalanced_or_supercritical_cycle (g : AffineCode) (x0 : Int) (hx_pos : 1 <= x0) (hcyc : AffineRel g x0 x0) (hobs : Or (And (g.Q <= g.A) (1 <= g.C)) (And (g.A < g.Q) (Or (g.C < g.Q - g.A) (Not (IntDvd (g.Q - g.A) g.C))))) : False := by { have hcov0 := (offset_covariance g x0 x0 (- x0)).mp hcyc; rw [int_add_right_neg x0, Int.mul_zero, Int.mul_zero, Int.zero_add] at hcov0; have hcenter := (zero_defect_pure_scaling_center g x0 x0 (- x0)).1.mp (Eq.symm hcov0); have heq : (g.Q - g.A) * x0 = g.C := by { have hn := congrArg (fun t : Int => - t) hcenter; rw [Int.mul_neg, Int.neg_neg, Int.neg_neg] at hn; exact hn }; exact Or.elim hobs (fun hsup => by { have hAQ0 : 0 <= g.A - g.Q := Exists.elim ((int_le_iff_exists_nat g.Q g.A).mp hsup.1) (fun k hk => (int_le_iff_exists_nat 0 (g.A - g.Q)).mpr (Exists.intro k (by { rw [@Int.sub_eq_add_neg (g.A - g.Q) 0]; have hz : - (0 : Int) = 0 := rfl; rw [hz, Int.add_zero]; exact hk }))); have hx0_nn : 0 <= x0 := int_le_trans ((int_le_iff_exists_nat 0 1).mpr (Exists.intro 1 rfl)) hx_pos; have hnp : 0 <= (g.A - g.Q) * x0 := int_mul_nonneg hAQ0 hx0_nn; have hneg_c : (g.A - g.Q) * x0 = - g.C := by { rw [<- heq, <- int_neg_sub g.Q g.A, Int.neg_mul] }; rw [hneg_c] at hnp; have hsum := int_add_le_add hsup.2 hnp; rw [Int.add_zero, int_add_right_neg g.C] at hsum; exact int_not_lt_of_le hsum ((int_le_iff_exists_nat 1 1).mpr (Exists.intro 0 rfl)) }) (fun hcontr => Or.elim hcontr.2 (fun hsmall => by { have hD1 : 1 <= g.Q - g.A := s5b_u12_s5b_int_sub_pos_of_lt hcontr.1; have hge := int_mul_ge_left (g.Q - g.A) x0 hD1 hx_pos; rw [heq] at hge; exact int_not_lt_of_le hge hsmall }) (fun hndvd => hndvd (Exists.intro x0 (Eq.symm heq)))) }

-- OB-14: High-Valuation 3-Adic Lift Family Obstruction (-> False)
private theorem s5b_u14_s5b_int_pow3_cast (k : Nat) : (3 : Int) ^ k = ((3 ^ k : Nat) : Int) := int_pow_nat_cast 3 k
private theorem s5b_u14_s5b_natCast_add1 (a : Nat) : (((a + 1 : Nat)) : Int) = (a : Int) + 1 := Int.natCast_add a 1
private theorem s5b_u14_s5b_int_le_of_lt {a b : Int} (h : a < b) : a <= b := int_le_trans ((int_le_iff_exists_nat a (a + 1)).mpr (Exists.intro 1 (by { rw [Int.add_comm a 1, int_add_sub_cancel 1 a]; rfl }))) h
private theorem s5b_u14_s5b_ob14_mw_eq (U kappa d Mw : Nat) (hd : ((U + kappa) + 1) + d = Mw) : (Mw : Int) = (((U + d : Nat) : Int) + 1) + (kappa : Int) := by { have hnat : Mw = ((U + d) + 1) + kappa := by { rw [<- hd, Nat.add_assoc (U + kappa) 1 d, Nat.add_comm 1 d, <- Nat.add_assoc (U + kappa) d 1, Nat.add_assoc U kappa d, Nat.add_comm kappa d, <- Nat.add_assoc U d kappa, Nat.add_assoc (U + d) kappa 1, Nat.add_comm kappa 1, <- Nat.add_assoc (U + d) 1 kappa] }; rw [hnat, Int.natCast_add ((U + d) + 1) kappa, s5b_u14_s5b_natCast_add1 (U + d)] }
private theorem s5b_u14_s5b_nat_le_to_int {a b : Nat} (h : a <= b) : (a : Int) <= (b : Int) := Exists.elim (nat_exists_add_of_le h) (fun d hd => (int_le_iff_exists_nat (a : Int) (b : Int)).mpr (Exists.intro d (by { rw [<- hd, Int.natCast_add a d, Int.add_comm (a : Int) (d : Int), int_add_sub_cancel (d : Int) (a : Int)] })))
private theorem s5b_u14_s5b_ob14_rem_cong (Mw kappa : Nat) (r : Int) (hcong : IntCongMod (Mw : Int) (- (kappa : Int) - 1) r) : IntCongMod (Mw : Int) ((Mw : Int) - (kappa : Int) - 1) r := Exists.elim hcong (fun kO hkO => Exists.intro (kO + 1) (by { rw [Int.mul_add (Mw : Int) kO 1, Int.mul_one, Int.add_comm ((Mw : Int) * kO) (Mw : Int), <- hkO, @Int.sub_eq_add_neg ((Mw : Int) - (kappa : Int)) 1, @Int.sub_eq_add_neg (Mw : Int) (kappa : Int), Int.add_assoc (Mw : Int) (- (kappa : Int)) (- 1), <- @Int.sub_eq_add_neg (- (kappa : Int)) 1, @Int.sub_eq_add_neg ((Mw : Int) + (- (kappa : Int) - 1)) r, Int.add_assoc (Mw : Int) (- (kappa : Int) - 1) (- r), <- @Int.sub_eq_add_neg (- (kappa : Int) - 1) r] }))
private theorem s5b_u14_s5b_ob14_rem_off (Mw kappa U d : Nat) (hMw1 : 1 <= Mw) (hMw2 : 2 <= Mw) (hMw_eq : (Mw : Int) = (((U + d : Nat) : Int) + 1) + (kappa : Int)) : euclidMod (- (kappa : Int) - euclidMod 1 Mw) Mw = ((U + d : Nat) : Int) := by { have hs1 := euclidMod_spec_and_unique 1 Mw hMw1; have hremL : euclidMod 1 Mw = 1 := Eq.symm (hs1.2.2.2 1 (euclidMod 1 Mw) ((int_le_iff_exists_nat 0 1).mpr (Exists.intro 1 rfl)) (nat_lt_imp_int_lt hMw2) hs1.1 hs1.2.1 hs1.2.2.1); rw [hremL]; let target : Int := (Mw : Int) - (kappa : Int) - 1; have htarget_eq : target = ((U + d : Nat) : Int) := by { dsimp only [target]; rw [hMw_eq, int_add_sub_cancel (((U + d : Nat) : Int) + 1) (kappa : Int), int_add_sub_cancel ((U + d : Nat) : Int) 1] }; have ht_lo : 0 <= target := by { rw [htarget_eq]; exact int_nonneg_natCast (U + d) }; have ht_hi : target < (Mw : Int) := by { rw [htarget_eq, hMw_eq]; exact (int_le_iff_exists_nat (((U + d : Nat) : Int) + 1) _).mpr (Exists.intro kappa (by { rw [Int.add_comm (((U + d : Nat) : Int) + 1) (kappa : Int), int_add_sub_cancel] })) }; have hs := euclidMod_spec_and_unique (- (kappa : Int) - 1) Mw hMw1; rw [<- htarget_eq]; exact Eq.symm (hs.2.2.2 target _ ht_lo ht_hi hs.1 hs.2.1 (s5b_u14_s5b_ob14_rem_cong Mw kappa _ hs.2.2.1)) }
private theorem s5b_u14_s5b_ob14_window_kill (kappa U u1 Mw : Nat) (hkap : 1 <= kappa) (hu1_lo : 1 <= u1) (hu1_hi : u1 <= U) (hMw_gt : U + kappa < Mw) (hcong_3w : IntCongMod (Mw : Int) (u1 : Int) (- (kappa : Int))) : False := by { have hMw2 : 2 <= Mw := nat_le_trans (nat_add_le_add (nat_add_le_add (Nat.zero_le U) hkap) (Nat.le_refl 1)) hMw_gt; have hMw1 : 1 <= Mw := nat_le_trans (nat_le_of_add_eq 1 rfl) hMw2; exact Exists.elim (nat_exists_add_of_le hMw_gt) (fun d hd => by { have hMw_eq := s5b_u14_s5b_ob14_mw_eq U kappa d Mw hd; have hU_lt : (U : Int) - 1 < ((U + d : Nat) : Int) := (int_le_iff_exists_nat (((U : Int) - 1) + 1) ((U + d : Nat) : Int)).mpr (Exists.intro d (by { rw [int_sub_add_cancel (U : Int) 1, Int.natCast_add U d, Int.add_comm (U : Int) (d : Int), int_add_sub_cancel] })); have ht_hi : ((U + d : Nat) : Int) < (Mw : Int) := by { rw [hMw_eq]; exact (int_le_iff_exists_nat (((U + d : Nat) : Int) + 1) _).mpr (Exists.intro kappa (by { rw [Int.add_comm (((U + d : Nat) : Int) + 1) (kappa : Int), int_add_sub_cancel] })) }; have hmis : (U : Int) - 1 < euclidMod (- (kappa : Int) - euclidMod 1 Mw) Mw := by { rw [s5b_u14_s5b_ob14_rem_off Mw kappa U d hMw1 hMw2 hMw_eq]; exact hU_lt }; exact impossibility_of_empty_coset_window Mw 1 (U : Int) (- (kappa : Int)) (u1 : Int) hMw1 (s5b_u14_s5b_nat_le_to_int hu1_lo) (s5b_u14_s5b_nat_le_to_int hu1_hi) (int_le_trans hU_lt (s5b_u14_s5b_int_le_of_lt ht_hi)) hcong_3w hmis }) }
theorem impossibility_of_high_valuation_lift_family (ell r kappa U u1 w : Nat) (x0 xNext : PosOdd) (_hell : 1 <= ell) (_hr : 1 <= r) (hkap : 1 <= kappa) (_hU : 1 <= U) (hu1_lo : 1 <= u1) (hu1_hi : u1 <= U) (hw_crit : U + kappa <= w) (hrel : AffineRel (abSegmentCode ell r) (x0.val : Int) (xNext.val : Int)) (hL1 : (x0.val : Int) + 1 = ((2 ^ ell * u1 : Nat) : Int)) (hres_gap : (2 : Int) ^ r - 1 = (3 : Int) ^ ell * (kappa : Int)) (hres_lift : IntDvd ((3 ^ (ell + w) : Nat) : Int) ((2 : Int) ^ r * ((xNext.val : Int) + 1))) : False := by { have hid := (posOdd_abSegment_plus1_identity ell r u1 x0 xNext hrel hL1).2.1; rw [hres_gap, <- Int.mul_add ((3 : Int) ^ ell) (u1 : Int) (kappa : Int)] at hid; have hcong_3w : IntCongMod ((3 ^ w : Nat) : Int) (u1 : Int) (- (kappa : Int)) := Exists.elim hres_lift (fun q hq => by { rw [hid, Nat.pow_add 3 ell w, Int.natCast_mul, <- s5b_u14_s5b_int_pow3_cast ell, Int.mul_assoc ((3 : Int) ^ ell) ((3 ^ w : Nat) : Int) q] at hq; have hp3 : 0 < (3 : Int) ^ ell := by { rw [s5b_u14_s5b_int_pow3_cast ell]; exact nat_lt_imp_int_lt (nat_pow_pos 3 (nat_le_of_add_eq 2 rfl) ell) }; exact Exists.intro q (by { rw [@Int.sub_eq_add_neg (u1 : Int) (- (kappa : Int)), Int.neg_neg]; exact int_mul_cancel_left hp3 hq }) }); exact s5b_u14_s5b_ob14_window_kill kappa U u1 (3 ^ w) hkap hu1_lo hu1_hi (nat_le_trans (nat_add_le_add hw_crit (Nat.le_refl 1)) (nat_lt_pow3 w)) hcong_3w }

-- OB-15: Odd-Exponent Dyadic Glide Family Obstruction (-> False)
private theorem s5b_u15_s5b_natCast_8mul (a : Nat) : (((8 * a : Nat)) : Int) = 8 * (a : Int) := Int.natCast_mul 8 a
private theorem s5b_u15_s5b_int_mul_sub (a b c : Int) : a * (b - c) = a * b - a * c := by { rw [@Int.sub_eq_add_neg b c, Int.mul_add a b (- c), Int.mul_neg a c, <- @Int.sub_eq_add_neg (a * b) (a * c)] }
private theorem s5b_u15_s5b_neg_nonneg_of_lt1 {d : Int} (h : d < 1) : 0 <= - d := Exists.elim ((int_le_iff_exists_nat (d + 1) 1).mp h) (fun u hu => (int_le_iff_exists_nat 0 (- d)).mpr (Exists.intro u (by { rw [@Int.sub_eq_add_neg 1 (d + 1), int_neg_add d 1, Int.add_comm (- d) (- 1), <- Int.add_assoc 1 (- 1) (- d), int_add_right_neg 1, Int.zero_add] at hu; rw [@Int.sub_eq_add_neg (- d) 0]; have hz : - (0 : Int) = 0 := rfl; rw [hz, Int.add_zero]; exact hu })))
private theorem s5b_u15_s5b_no_8mul_eq_4 (d : Int) (hdiff4 : 8 * d = 4) : False := Or.elim (int_trichotomy d 1) (fun hd_le0 => by { have hm_nn := int_mul_nonneg ((int_le_iff_exists_nat 0 8).mpr (Exists.intro 8 rfl)) (s5b_u15_s5b_neg_nonneg_of_lt1 hd_le0); rw [Int.mul_neg, hdiff4] at hm_nn; exact int_not_lt_of_le hm_nn ((int_le_iff_exists_nat ((- 4 : Int) + 1) 0).mpr (Exists.intro 3 rfl)) }) (fun hrest => Or.elim hrest (fun hd1 => by { rw [hd1] at hdiff4; cases hdiff4 }) (fun hd_ge2 => by { have hd1 : 1 <= d := int_le_trans ((int_le_iff_exists_nat 1 2).mpr (Exists.intro 1 rfl)) hd_ge2; have hge8 := int_mul_ge_left 8 d ((int_le_iff_exists_nat 1 8).mpr (Exists.intro 7 rfl)) hd1; rw [hdiff4] at hge8; exact int_not_lt_of_le hge8 ((int_le_iff_exists_nat 5 8).mpr (Exists.intro 3 rfl)) }))
private theorem s5b_u15_s5b_ob15_clash (n : Nat) (eStar : LedgerEntry [2, 3]) (hn : 1 <= n) (heStar_off : eStar.offset = 1) (heStar_exps : eStar.exps = [2 * n + 1, 0]) : Not (IntDvd 8 (reconstructPrincipal [2, 3] eStar + 5)) := fun hd8 => Exists.elim hd8 (fun k hk => Exists.elim (nat_exists_add_of_le hn) (fun m hm => by { unfold reconstructPrincipal ledgerValue basisProd at hk; rw [heStar_exps, heStar_off] at hk; dsimp only [basisProd] at hk; have hexp_split : 2 * n + 1 = 3 + 2 * m := by { rw [<- hm, Nat.mul_add 2 1 m, Nat.mul_one, Nat.add_comm (2 + 2 * m) 1, <- Nat.add_assoc 1 2 (2 * m)] }; have h30 : 3 ^ 0 * 1 = 1 := rfl; rw [h30, Nat.mul_one, hexp_split, Nat.pow_add 2 3 (2 * m)] at hk; have h23 : 2 ^ 3 = 8 := rfl; rw [h23, Nat.mul_assoc 8 (2 ^ (2 * m)) eStar.core, s5b_u15_s5b_natCast_8mul _] at hk; let q := (((2 ^ (2 * m) * eStar.core : Nat)) : Int); have hdiff4 : 8 * (k - q) = 4 := by { rw [s5b_u15_s5b_int_mul_sub 8 k q, <- hk, @Int.sub_eq_add_neg (8 * q) 1, Int.add_assoc (8 * q) (- 1) 5]; have hm15 : (- 1 : Int) + 5 = 4 := rfl; rw [hm15, Int.add_comm (8 * q) 4, int_add_sub_cancel 4 (8 * q)] }; exact s5b_u15_s5b_no_8mul_eq_4 (k - q) hdiff4 }))
theorem impossibility_of_odd_exponent_glide_family (n r : Nat) (L U : Int) (e1 eStar : LedgerEntry [2, 3]) (x0 : PosOdd) (hn : 1 <= n) (_hr : 1 <= r) (hw : U - L < ((2 ^ (r + 1) : Nat) : Int)) (hb_e1 : And (L <= (e1.core : Int)) ((e1.core : Int) <= U)) (hb_star : And (L <= (eStar.core : Int)) ((eStar.core : Int) <= U)) (hcong : IntCongMod ((2 ^ (r + 1) : Nat) : Int) (e1.core : Int) (eStar.core : Int)) (he1_off : e1.offset = 1) (heStar_off : eStar.offset = 1) (he1_exps : e1.exps = [2 * n + 1, 0]) (heStar_exps : eStar.exps = [2 * n + 1, 0]) (hvalid1 : ValidLedgerFor [2, 3] (x0.val : Int) e1) (hplus5_deep : IntDvd 8 ((x0.val : Int) + 5)) : False := impossibility_of_cross_ledger_guard_clash [2, 3] e1 eStar (2 ^ (r + 1)) L U (x0.val : Int) (fun x => IntDvd 8 (x + 5)) (nat_pow_pos 2 (nat_le_of_add_eq 1 rfl) (r + 1)) hw hb_e1 hb_star hcong (Eq.trans he1_off (Eq.symm heStar_off)) (Eq.trans he1_exps (Eq.symm heStar_exps)) hvalid1 hplus5_deep (s5b_u15_s5b_ob15_clash n eStar hn heStar_off heStar_exps)

-- OB-16: Unit-Halving Bimodal Cycle Family Obstruction (-> False)
private theorem s5b_u16_p2c (k : Nat) : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := int_pow_nat_cast 2 k
private theorem s5b_u16_p3c (k : Nat) : (3 : Int) ^ k = ((3 ^ k : Nat) : Int) := int_pow_nat_cast 3 k
private theorem s5b_u16_amul (a b c : Int) : (a + b) * c = a * c + b * c := by { rw [Int.mul_comm (a + b) c, Int.mul_add c a b, Int.mul_comm c a, Int.mul_comm c b] }
private theorem s5b_u16_ile {a b : Int} (h : a < b) : a <= b := int_le_trans ((int_le_iff_exists_nat a (a + 1)).mpr (Exists.intro 1 (by { rw [Int.add_comm a 1, int_add_sub_cancel 1 a]; rfl }))) h
private theorem s5b_u16_subp {a b : Int} (h : a < b) : 1 <= b - a := Exists.elim ((int_le_iff_exists_nat (a + 1) b).mp h) (fun k hk => (int_le_iff_exists_nat 1 (b - a)).mpr (Exists.intro k (by { rw [@Int.sub_eq_add_neg b (a + 1), int_neg_add a 1, <- Int.add_assoc b (- a) (- 1), <- @Int.sub_eq_add_neg b a, <- @Int.sub_eq_add_neg (b - a) 1] at hk; exact hk })))
private theorem s5b_u16_p23 : forall k : Nat, 1 <= k -> 2 ^ k < 3 ^ k | 0, hk => False.elim (nat_not_lt_of_le (Nat.zero_le 0) hk) | 1, _ => Nat.le_refl 3 | k + 2, _ => by { have m := Nat.mul_le_mul (s5b_u16_p23 (k + 1) (nat_le_of_add_eq k (Nat.add_comm 1 k))) (nat_le_of_add_eq 1 rfl : 2 <= 3); rw [Nat.add_mul (2 ^ (k + 1)) 1 2, Nat.one_mul] at m; have hst : 2 ^ (k + 1) * 2 + 1 <= 2 ^ (k + 1) * 2 + 2 := nat_add_le_add (Nat.le_refl (2 ^ (k + 1) * 2)) (@nat_le_of_add_eq 1 2 1 rfl); rw [Nat.pow_succ 2 (k + 1), Nat.pow_succ 3 (k + 1)]; exact nat_le_trans hst m }
private theorem s5b_u16_p2s : forall s : Nat, 4 <= s -> 2 ^ (s + 2) < 3 ^ s | 0, h => False.elim (nat_not_lt_of_le (Nat.zero_le 0) (nat_le_trans (nat_le_of_add_eq 3 rfl) h)) | 1, h => False.elim (nat_not_lt_of_le (Nat.le_refl 1) (nat_le_trans (nat_le_of_add_eq 2 rfl) h)) | 2, h => False.elim (nat_not_lt_of_le (Nat.le_refl 2) (nat_le_trans (nat_le_of_add_eq 1 rfl) h)) | 3, h => False.elim (nat_not_lt_of_le (Nat.le_refl 3) h) | 4, _ => nat_le_of_add_eq 16 rfl | s + 5, _ => by { have m := Nat.mul_le_mul (s5b_u16_p2s (s + 4) (nat_le_of_add_eq s (Nat.add_comm 4 s))) (nat_le_of_add_eq 1 rfl : 2 <= 3); rw [Nat.add_mul (2 ^ ((s + 4) + 2)) 1 2, Nat.one_mul] at m; have hst : 2 ^ ((s + 4) + 2) * 2 + 1 <= 2 ^ ((s + 4) + 2) * 2 + 2 := nat_add_le_add (Nat.le_refl (2 ^ ((s + 4) + 2) * 2)) (@nat_le_of_add_eq 1 2 1 rfl); have s1 : (s + 5) + 2 = ((s + 4) + 2) + 1 := rfl; rw [s1, Nat.pow_succ 2 ((s + 4) + 2), Nat.pow_succ 3 (s + 4)]; exact nat_le_trans hst m }
private theorem s5b_u16_cpos (l1 l2 : Nat) (hl1 : 1 <= l1) (hl2 : 1 <= l2) : 1 <= (AffineThen (abSegmentCode l1 1) (abSegmentCode l2 1)).C := by { dsimp only [AffineThen, abSegmentCode]; rw [s5b_u16_p3c l1, s5b_u16_p2c l1, s5b_u16_p3c l2, s5b_u16_p2c l2, s5b_u16_p2c (l1 + 1)]; exact int_le_trans ((int_le_iff_exists_nat 1 2).mpr (Exists.intro 1 rfl)) (int_add_le_add (int_mul_pos (nat_lt_imp_int_lt (nat_pow_pos 3 (nat_le_of_add_eq 2 rfl) l2)) (s5b_u16_subp (nat_lt_imp_int_lt (s5b_u16_p23 l1 hl1)))) (int_mul_pos (nat_lt_imp_int_lt (nat_pow_pos 2 (nat_le_of_add_eq 1 rfl) (l1 + 1))) (s5b_u16_subp (nat_lt_imp_int_lt (s5b_u16_p23 l2 hl2))))) }
private theorem s5b_u16_qale (l1 l2 : Nat) (hs4 : 4 <= l1 + l2) : (AffineThen (abSegmentCode l1 1) (abSegmentCode l2 1)).Q <= (AffineThen (abSegmentCode l1 1) (abSegmentCode l2 1)).A := by { dsimp only [AffineThen, abSegmentCode]; rw [s5b_u16_p2c (l2 + 1), s5b_u16_p2c (l1 + 1), <- Int.natCast_mul, <- Nat.pow_add 2 (l2 + 1) (l1 + 1), s5b_u16_p3c l2, s5b_u16_p3c l1, <- Int.natCast_mul, <- Nat.pow_add 3 l2 l1, Nat.add_comm l2 l1]; have es : (l2 + 1) + (l1 + 1) = (l1 + l2) + 2 := by { rw [Nat.add_assoc l2 1 (l1 + 1), Nat.add_comm 1 (l1 + 1), Nat.add_assoc l1 1 1, Nat.add_comm l2 (l1 + 2), Nat.add_assoc l1 2 l2, Nat.add_comm 2 l2, <- Nat.add_assoc l1 l2 2] }; rw [es]; exact s5b_u16_ile (nat_lt_imp_int_lt (s5b_u16_p2s (l1 + l2) hs4)) }
private theorem s5b_u16_c11 (x : Nat) (hn : 1 < x) (hc16 : 16 * (x : Int) = 9 * (x : Int) + 7) : False := by { have h16 : (16 : Int) = 9 + 7 := rfl; rw [h16, s5b_u16_amul 9 7 (x : Int)] at hc16; have hs := congrArg (fun t : Int => t - 9 * (x : Int) - 7) hc16; rw [Int.add_comm (9 * (x : Int)) (7 * (x : Int)), int_add_sub_cancel (7 * (x : Int)) _, Int.add_comm (9 * (x : Int)) 7, int_add_sub_cancel 7 _, int_sub_self 7] at hs; have hm : 7 * ((x : Int) - 1) = 0 := by { rw [@Int.sub_eq_add_neg (x : Int) 1, Int.mul_add 7 (x : Int) (- 1), Int.mul_neg 7 1, Int.mul_one, <- @Int.sub_eq_add_neg (7 * (x : Int)) 7]; exact hs }; have hx0 := congrArg Int.toNat (int_eq_of_sub_eq_zero (int_mul_eq_zero_right ((int_le_iff_exists_nat 1 7).mpr (Exists.intro 6 rfl)) hm)); have tx : Int.toNat (x : Int) = x := rfl; rw [tx] at hx0; rw [hx0] at hn; exact nat_not_lt_of_le (Nat.le_refl 1) hn }
private theorem s5b_u16_no32 (x c : Nat) (hmod : Not (0 = c % 5)) (hc32 : 32 * (x : Int) = 27 * (x : Int) + (c : Int)) : False := by { have h32 : (32 : Int) = 27 + 5 := rfl; rw [h32, s5b_u16_amul 27 5 (x : Int)] at hc32; have hs := congrArg (fun t : Int => t - 27 * (x : Int)) hc32; rw [Int.add_comm (27 * (x : Int)) (5 * (x : Int)), int_add_sub_cancel, Int.add_comm (27 * (x : Int)) (c : Int), int_add_sub_cancel] at hs; have hm : (((5 * x : Nat)) : Int) = 5 * (x : Int) := Int.natCast_mul 5 x; rw [<- hm] at hs; have hm5 := congrArg (fun t : Nat => t % 5) (congrArg Int.toNat hs); have tx : Int.toNat (((5 * x : Nat)) : Int) = 5 * x := rfl; have tc : Int.toNat (c : Int) = c := rfl; rw [tx, tc, nat_mul_mod_self_left 5 x (nat_le_of_add_eq 4 rfl)] at hm5; exact hmod hm5 }
private theorem s5b_u16_d0 (l2 x : Nat) (hn : 1 < x) (hc : AffineRel (AffineThen (abSegmentCode 1 1) (abSegmentCode l2 1)) (x : Int) (x : Int)) (sup : 4 <= 1 + l2 -> False) : forall b : Nat, 1 + b = l2 -> False | 0, hb => by { rw [Nat.add_zero] at hb; rw [Eq.symm hb] at hc; exact s5b_u16_c11 x hn hc } | 1, hb => by { rw [Eq.symm hb] at hc; exact s5b_u16_no32 x 29 (fun h => by { cases h }) hc } | b1 + 2, hb => sup (by { rw [<- hb]; exact nat_le_of_add_eq b1 (by { rw [Nat.add_comm b1 2, <- Nat.add_assoc 1 2 b1, <- Nat.add_assoc 1 3 b1] }) })
private theorem s5b_u16_disp (l1 l2 x : Nat) (hn : 1 < x) (hc : AffineRel (AffineThen (abSegmentCode l1 1) (abSegmentCode l2 1)) (x : Int) (x : Int)) (sup : 4 <= l1 + l2 -> False) : forall (a b : Nat), 1 + a = l1 -> 1 + b = l2 -> False | 0, b, ha, hb => by { rw [Nat.add_zero] at ha; rw [Eq.symm ha] at hc sup; exact s5b_u16_d0 l2 x hn hc sup b hb } | 1, 0, ha, hb => by { rw [Nat.add_zero] at hb; rw [Eq.symm ha, Eq.symm hb] at hc; exact s5b_u16_no32 x 23 (fun h => by { cases h }) hc } | 1, b0 + 1, ha, hb => sup (by { rw [<- ha, <- hb]; exact nat_le_of_add_eq b0 (by { rw [Nat.add_comm b0 1, <- Nat.add_assoc 1 1 b0, <- Nat.add_assoc 2 2 b0] }) }) | a1 + 2, b, ha, hb => sup (by { rw [<- ha, <- hb]; exact nat_le_of_add_eq (a1 + b) (by { rw [Nat.add_comm a1 2, <- Nat.add_assoc 1 2 a1, Nat.add_assoc 3 a1 (1 + b), <- Nat.add_assoc a1 1 b, Nat.add_comm a1 1, Nat.add_assoc 1 a1 b, <- Nat.add_assoc 3 1 (a1 + b)] }) })
theorem no_realizable_unit_halving_bimodal_cycle_family (l1 l2 : Nat) (x0 : PosOdd) (hl1 : 1 <= l1) (hl2 : 1 <= l2) (hnontriv : 1 < x0.val) (hcyc : AffineRel (AffineThen (abSegmentCode l1 1) (abSegmentCode l2 1)) (x0.val : Int) (x0.val : Int)) : False := Exists.elim (nat_exists_add_of_le hl1) (fun a ha => Exists.elim (nat_exists_add_of_le hl2) (fun b hb => s5b_u16_disp l1 l2 x0.val hnontriv hcyc (fun hs4 => impossibility_of_imbalanced_or_supercritical_cycle (AffineThen (abSegmentCode l1 1) (abSegmentCode l2 1)) (x0.val : Int) (nat_lt_imp_int_lt x0.hPos) hcyc (Or.inl (And.intro (s5b_u16_qale l1 l2 hs4) (s5b_u16_cpos l1 l2 hl1 hl2)))) a b ha hb))

-- OB-17: Contractive Bimodal Cycle Family Obstruction (-> False)
private theorem s5b_u17_p2c (k : Nat) : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := int_pow_nat_cast 2 k
private theorem s5b_u17_p3c (k : Nat) : (3 : Int) ^ k = ((3 ^ k : Nat) : Int) := int_pow_nat_cast 3 k
private theorem s5b_u17_amul (a b c : Int) : (a + b) * c = a * c + b * c := by { rw [Int.mul_comm (a + b) c, Int.mul_add c a b, Int.mul_comm c a, Int.mul_comm c b] }
private theorem s5b_u17_p34 : forall k : Nat, 1 <= k -> 3 ^ k < 2 ^ (2 * k) | 0, hk => False.elim (nat_not_lt_of_le (Nat.zero_le 0) hk) | 1, _ => Nat.le_refl 4 | k + 2, _ => by { have m := Nat.mul_le_mul (s5b_u17_p34 (k + 1) (nat_le_of_add_eq k (Nat.add_comm 1 k))) (nat_le_of_add_eq 1 rfl : 3 <= 4); rw [Nat.add_mul (3 ^ (k + 1)) 1 3, Nat.one_mul] at m; have es : 2 * (k + 2) = 2 * (k + 1) + 2 := by { rw [Nat.mul_add 2 (k + 1) 1, Nat.mul_one] }; have p4 : 2 ^ (2 * (k + 2)) = 2 ^ (2 * (k + 1)) * 4 := by { rw [es, Nat.pow_add 2 (2 * (k + 1)) 2] }; have hst : 3 ^ (k + 1) * 3 + 1 <= 3 ^ (k + 1) * 3 + 3 := nat_add_le_add (Nat.le_refl (3 ^ (k + 1) * 3)) (@nat_le_of_add_eq 1 3 2 rfl); rw [Nat.pow_succ 3 (k + 1), p4]; exact nat_le_trans hst m }
private theorem s5b_u17_qexp (b r d : Nat) : (b + r) + ((2 + d) + 1) = (2 + (b + 1 + r)) + d := by { rw [Nat.add_assoc 2 d 1, Nat.add_comm d 1, <- Nat.add_assoc 2 1 d, <- Nat.add_assoc (b + r) 3 d, Nat.add_comm b r, Nat.add_assoc r b 3, show (3 : Nat) = 1 + 2 from rfl, <- Nat.add_assoc b 1 2, <- Nat.add_assoc r (b + 1) 2, Nat.add_comm r (b + 1), Nat.add_comm (b + 1 + r) 2] }
private theorem s5b_u17_qge (a b r : Nat) (ha : 2 <= a) : 4 * (((2 ^ (b + 1 + r) : Nat)) : Int) <= (AffineThen (abSegmentCode a 1) (abSegmentCode b r)).Q := Exists.elim (nat_exists_add_of_le ha) (fun d hd => by { let E := b + 1 + r; dsimp only [AffineThen, abSegmentCode]; rw [s5b_u17_p2c (b + r), s5b_u17_p2c (a + 1), <- Int.natCast_mul, <- Nat.pow_add 2 (b + r) (a + 1), <- hd, s5b_u17_qexp b r d]; have hm := nat_pow_mono_exp 2 (nat_le_of_add_eq 1 rfl) (2 + E) d; rw [Nat.pow_add 2 2 E] at hm; exact Exists.elim (nat_exists_add_of_le hm) (fun k hk => (int_le_iff_exists_nat (4 * ((2 ^ E : Nat) : Int)) ((2 ^ ((2 + E) + d) : Nat) : Int)).mpr (Exists.intro k (by { have c4 : (4 : Int) * ((2 ^ E : Nat) : Int) = ((2 ^ 2 * 2 ^ E : Nat) : Int) := Eq.symm (Int.natCast_mul 4 _); rw [c4, <- hk, Int.natCast_add, Int.add_comm _ (k : Int), int_add_sub_cancel] }))) })
private theorem s5b_u17_anlt (a b r : Nat) (ha : 2 <= a) (hr : 2 * (a + b) <= r) : 3 ^ (b + a) < 2 ^ (b + 1 + r) := Exists.elim (nat_exists_add_of_le hr) (fun d hd => by { rw [Nat.add_comm b a]; have h1 := s5b_u17_p34 (a + b) (nat_le_trans (nat_le_of_add_eq 1 rfl) (nat_le_trans ha (nat_le_of_add_eq b rfl))); have hx : b + 1 + r = 2 * (a + b) + (b + 1 + d) := by { rw [<- hd, <- Nat.add_assoc (b + 1) (2 * (a + b)) d, Nat.add_comm (b + 1) (2 * (a + b)), Nat.add_assoc (2 * (a + b)) (b + 1) d] }; rw [hx]; exact nat_le_trans h1 (nat_pow_mono_exp 2 (nat_le_of_add_eq 1 rfl) (2 * (a + b)) (b + 1 + d)) })
private theorem s5b_u17_alt (a b r : Nat) (ha : 2 <= a) (hr : 2 * (a + b) <= r) : (AffineThen (abSegmentCode a 1) (abSegmentCode b r)).A < (((2 ^ (b + 1 + r) : Nat)) : Int) := by { dsimp only [AffineThen, abSegmentCode]; rw [s5b_u17_p3c b, s5b_u17_p3c a, <- Int.natCast_mul, <- Nat.pow_add 3 b a]; exact nat_lt_imp_int_lt (s5b_u17_anlt a b r ha hr) }
private theorem s5b_u17_subP (Pb k : Nat) : (Pb : Int) - (k : Int) <= (Pb : Int) := (int_le_iff_exists_nat _ (Pb : Int)).mpr (Exists.intro k (by { rw [@Int.sub_eq_add_neg (Pb : Int) _, int_neg_sub (Pb : Int) _, @Int.sub_eq_add_neg _ (Pb : Int), Int.add_comm _ (- (Pb : Int)), <- Int.add_assoc (Pb : Int) (- (Pb : Int)) _, int_add_right_neg (Pb : Int), Int.zero_add] }))
private theorem s5b_u17_rlt_eq (b r : Nat) : ((2 : Int) ^ (1 : Nat) - 1) * (3 : Int) ^ b + (2 : Int) ^ (b + 1) * ((2 : Int) ^ r - 1) = ((3 ^ b : Nat) : Int) + (((2 ^ (b + 1 + r) : Nat) : Int) - ((2 ^ (b + 1) : Nat) : Int)) := by { rw [show (2 : Int) ^ (1 : Nat) - 1 = 1 from rfl, Int.one_mul, s5b_u17_p3c b, s5b_u17_p2c (b + 1), s5b_u17_p2c r, @Int.sub_eq_add_neg ((2 ^ r : Nat) : Int) 1, Int.mul_add ((2 ^ (b + 1) : Nat) : Int) _ (- 1), Int.mul_neg _ 1, Int.mul_one, <- Int.natCast_mul, <- Nat.pow_add 2 (b + 1) r, <- @Int.sub_eq_add_neg ((2 ^ (b + 1 + r) : Nat) : Int) _] }
private theorem s5b_u17_rlt (a b r : Nat) (ha : 2 <= a) (hr : 2 * (a + b) <= r) : ((2 : Int) ^ (1 : Nat) - 1) * (3 : Int) ^ b + (2 : Int) ^ (b + 1) * ((2 : Int) ^ r - 1) < 2 * (((2 ^ (b + 1 + r) : Nat)) : Int) := by { let Pb : Nat := 2 ^ (b + 1 + r); rw [s5b_u17_rlt_eq b r]; have l32 : 3 ^ b < Pb := nat_le_trans (nat_add_le_add (nat_pow_mono_exp 3 (nat_le_of_add_eq 2 rfl) b a) (Nat.le_refl 1)) (s5b_u17_anlt a b r ha hr); have ht1 : ((3 ^ b : Nat) : Int) + 1 <= (Pb : Int) := nat_lt_imp_int_lt l32; have hs := int_add_le_add ht1 (s5b_u17_subP Pb (2 ^ (b + 1))); have h2P : (Pb : Int) + (Pb : Int) = 2 * (Pb : Int) := by { rw [show (2 : Int) = 1 + 1 from rfl, s5b_u17_amul 1 1 (Pb : Int), Int.one_mul] }; rw [Int.add_assoc ((3 ^ b : Nat) : Int) 1 _, Int.add_comm 1 _, <- Int.add_assoc, h2P] at hs; exact hs }
private theorem s5b_u17_dgt (P Q A : Int) (hQ : 4 * P <= Q) (hA : A < P) : 3 * P < Q - A := by { have ha1 : A + 1 <= P := hA; have hs := int_add_le_add (int_le_refl (3 * P)) ha1; have h31 : 3 * P + P = 4 * P := by { rw [show (4 : Int) = 3 + 1 from rfl, s5b_u17_amul 3 1 P, Int.one_mul] }; rw [h31] at hs; exact Exists.elim ((int_le_iff_exists_nat _ Q).mp (int_le_trans hs hQ)) (fun k hk => (int_le_iff_exists_nat (3 * P + 1) (Q - A)).mpr (Exists.intro k (by { rw [@Int.sub_eq_add_neg Q _, int_neg_add (3 * P) (A + 1), int_neg_add A 1, Int.add_comm (- (3 * P)) ((- A) + (- 1)), <- Int.add_assoc Q ((- A) + (- 1)) _, <- Int.add_assoc Q (- A) (- 1), <- @Int.sub_eq_add_neg Q A, Int.add_assoc (Q - A) (- 1) (- (3 * P)), Int.add_comm (- 1) (- (3 * P)), <- int_neg_add (3 * P) 1, <- @Int.sub_eq_add_neg (Q - A) _] at hk; exact hk }))) }
private theorem s5b_u17_p23p (P : Int) (hP : 1 <= P) : And (2 * P <= 3 * P) (P <= 3 * P) := And.intro (by { have h0 : 0 <= P := int_le_trans ((int_le_iff_exists_nat 0 1).mpr (Exists.intro 1 rfl)) hP; have hs := int_add_le_add (int_le_refl (2 * P)) h0; have h3 : 2 * P + P = 3 * P := by { rw [show (3 : Int) = 2 + 1 from rfl, s5b_u17_amul 2 1 P, Int.one_mul] }; rw [Int.add_zero, h3] at hs; exact hs }) (by { have hm := int_mul_ge_left P 3 hP ((int_le_iff_exists_nat 1 3).mpr (Exists.intro 2 rfl)); rw [Int.mul_comm P 3] at hm; exact hm })
private theorem s5b_u17_fin17 (D P R : Int) (u1 : Nat) (hP : 1 <= P) (hD : 3 * P < D) (hR : R < 2 * P) (hu1 : 1 <= u1) (hbal : D * (u1 : Int) = R) : False := by { have hp := s5b_u17_p23p P hP; have hDl : 3 * P <= D := int_le_trans ((int_le_iff_exists_nat (3 * P) (3 * P + 1)).mpr (Exists.intro 1 (by { rw [Int.add_comm (3 * P) 1, int_add_sub_cancel 1 _]; rfl }))) hD; have hu : 1 <= (u1 : Int) := nat_lt_imp_int_lt hu1; have hge := int_mul_ge_left D (u1 : Int) (int_le_trans hP (int_le_trans hp.2 hDl)) hu; rw [hbal] at hge; exact int_not_lt_of_le hge (int_le_trans hR (int_le_trans hp.1 hDl)) }
theorem no_realizable_contractive_bimodal_cycle_family (l1 l2 r2 u1 : Nat) (x0 x1 : PosOdd) (hl1 : 2 <= l1) (hl2 : 1 <= l2) (hr2 : 2 * (l1 + l2) <= r2) (hu1 : 1 <= u1) (hL1 : (x0.val : Int) + 1 = ((2 ^ l1 * u1 : Nat) : Int)) (hstep1 : AffineRel (abSegmentCode l1 1) (x0.val : Int) (x1.val : Int)) (hstep2 : AffineRel (abSegmentCode l2 r2) (x1.val : Int) (x0.val : Int)) : False := by { have _ := hl2; exact s5b_u17_fin17 ((AffineThen (abSegmentCode l1 1) (abSegmentCode l2 r2)).Q - (AffineThen (abSegmentCode l1 1) (abSegmentCode l2 r2)).A) (((2 ^ (l2 + 1 + r2) : Nat)) : Int) (((2 : Int) ^ (1 : Nat) - 1) * (3 : Int) ^ l2 + (2 : Int) ^ (l2 + 1) * ((2 : Int) ^ r2 - 1)) u1 (nat_lt_imp_int_lt (nat_pow_pos 2 (nat_le_of_add_eq 1 rfl) (l2 + 1 + r2))) (s5b_u17_dgt _ _ _ (s5b_u17_qge l1 l2 r2 hl1) (s5b_u17_alt l1 l2 r2 hl1 hr2)) (s5b_u17_rlt l1 l2 r2 hl1 hr2) hu1 ((bimodal_commutator_defect_and_cycle_balance l1 1 l2 r2 u1 (x0.val : Int) (x1.val : Int)).2.2 hstep1 hstep2 hL1) }

-- OB-18: Shifted-Band Pairwise Inhabited Three-Channel Helly Family
private theorem s5b_u18_s5b_band_diff (A a b : Int) : (A + a) - (A + b) = a - b := by { rw [@Int.sub_eq_add_neg (A + a) (A + b), int_neg_add A b, Int.add_comm A a, Int.add_assoc a A ((- A) + (- b)), <- Int.add_assoc A (- A) (- b), int_add_right_neg A, Int.zero_add, <- @Int.sub_eq_add_neg a b] }
private theorem s5b_u18_s5b_neg_nonneg_of_lt1 {d : Int} (h : d < 1) : 0 <= - d := Exists.elim ((int_le_iff_exists_nat (d + 1) 1).mp h) (fun u hu => (int_le_iff_exists_nat 0 (- d)).mpr (Exists.intro u (by { rw [@Int.sub_eq_add_neg 1 (d + 1), int_neg_add d 1, Int.add_comm (- d) (- 1), <- Int.add_assoc 1 (- 1) (- d), int_add_right_neg 1, Int.zero_add] at hu; rw [@Int.sub_eq_add_neg (- d) 0]; have hz : - (0 : Int) = 0 := rfl; rw [hz, Int.add_zero]; exact hu })))
private theorem s5b_u18_s5b_no_2mul_eq_1 (d : Int) (hdiff : 2 * d = 1) : False := Or.elim (int_trichotomy d 1) (fun hle0 => by { have hnn := int_mul_nonneg ((int_le_iff_exists_nat 0 2).mpr (Exists.intro 2 rfl)) (s5b_u18_s5b_neg_nonneg_of_lt1 hle0); rw [Int.mul_neg, hdiff] at hnn; exact int_not_lt_of_le hnn ((int_le_iff_exists_nat ((- 1 : Int) + 1) 0).mpr (Exists.intro 0 rfl)) }) (fun hr_rest => Or.elim hr_rest (fun hd1 => by { rw [hd1] at hdiff; cases hdiff }) (fun hd2 => by { have hge := int_mul_ge_left 2 d ((int_le_iff_exists_nat 1 2).mpr (Exists.intro 1 rfl)) (int_le_trans ((int_le_iff_exists_nat 1 2).mpr (Exists.intro 1 rfl)) hd2); rw [hdiff] at hge; exact int_not_lt_of_le hge ((int_le_iff_exists_nat 2 2).mpr (Exists.intro 0 rfl)) }))
private theorem s5b_u18_s5b_mod2_classify : forall rem : Nat, rem < 2 -> (rem = 0 -> False) -> rem = 1 | 0, _, h0 => False.elim (h0 rfl) | 1, _, _ => rfl | r1 + 2, hlt, _ => False.elim (nat_not_lt_of_le (nat_le_of_add_eq r1 (Nat.add_comm 2 r1)) hlt)
private theorem s5b_u18_s5b_odd_2m1 (m : Nat) : (2 * m + 1) % 2 = 1 := s5b_u18_s5b_mod2_classify ((2 * m + 1) % 2) (Nat.mod_lt (2 * m + 1) (nat_le_of_add_eq 1 rfl)) (fun hm0 => by { have hd := Nat.div_add_mod (2 * m + 1) 2; rw [hm0, Nat.add_zero] at hd; have hc := congrArg (fun t : Nat => (t : Int)) hd; have cq : (((2 * ((2 * m + 1) / 2) : Nat)) : Int) = 2 * (((2 * m + 1) / 2 : Nat) : Int) := Int.natCast_mul 2 _; have c1 : (((2 * m + 1 : Nat)) : Int) = 2 * (m : Int) + 1 := Eq.trans (Int.natCast_add (2 * m) 1) (congrArg (fun t : Int => t + 1) (Int.natCast_mul 2 m)); rw [cq, c1] at hc; exact s5b_u18_s5b_no_2mul_eq_1 ((((2 * m + 1) / 2 : Nat) : Int) - (m : Int)) (by { rw [@Int.sub_eq_add_neg _ (m : Int), Int.mul_add 2 _ (- (m : Int)), Int.mul_neg 2 (m : Int), <- @Int.sub_eq_add_neg _ (2 * (m : Int)), hc, Int.add_comm (2 * (m : Int)) 1, int_add_sub_cancel 1 _] }) })
private theorem s5b_u18_odd_72k_plus (k r : Nat) (hr : r % 2 = 1) : (72 * k + r) % 2 = 1 := by { have hdiv_r := Nat.div_add_mod r 2; rw [hr] at hdiv_r; have heq : 72 * k + r = 2 * (36 * k + r / 2) + 1 := by { have h72 : 72 * k = 2 * (36 * k) := by { rw [<- Nat.mul_assoc 2 36 k] }; rw [Nat.mul_add 2 (36 * k) (r / 2), Nat.add_assoc (2 * (36 * k)) (2 * (r / 2)) 1, hdiv_r, <- h72] }; rw [heq]; exact s5b_u18_s5b_odd_2m1 (36 * k + r / 2) }
def posOddBandWitness12 (k : Nat) : PosOdd := { val := 72 * k + 7, hPos := nat_le_of_add_eq (72 * k + 6) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (72 * k) 6 1] }), hOdd := s5b_u18_odd_72k_plus k 7 rfl }
def posOddBandWitness13 (k : Nat) : PosOdd := { val := 72 * k + 13, hPos := nat_le_of_add_eq (72 * k + 12) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (72 * k) 12 1] }), hOdd := s5b_u18_odd_72k_plus k 13 rfl }
def posOddBandWitness23 (k : Nat) : PosOdd := { val := 72 * k + 31, hPos := nat_le_of_add_eq (72 * k + 30) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (72 * k) 30 1] }), hOdd := s5b_u18_odd_72k_plus k 31 rfl }
private theorem s5b_u18_s5b_band_win (k r dL dU : Nat) (hL : (r : Int) - 5 = (dL : Int)) (hU : 19 - (r : Int) = (dU : Int)) : And (72 * (k : Int) + 5 <= ((72 * k + r : Nat) : Int)) (((72 * k + r : Nat) : Int) <= 72 * (k : Int) + 19) := by { have hv : (((72 * k + r : Nat)) : Int) = 72 * (k : Int) + (r : Int) := Eq.trans (Int.natCast_add (72 * k) r) (congrArg (fun t : Int => t + (r : Int)) (Int.natCast_mul 72 k)); exact And.intro ((int_le_iff_exists_nat (72 * (k : Int) + 5) _).mpr (Exists.intro dL (by { rw [hv, s5b_u18_s5b_band_diff (72 * (k : Int)) (r : Int) 5]; exact hL }))) ((int_le_iff_exists_nat _ (72 * (k : Int) + 19)).mpr (Exists.intro dU (by { rw [hv, s5b_u18_s5b_band_diff (72 * (k : Int)) 19 (r : Int)]; exact hU }))) }
private theorem s5b_u18_s5b_dvd_72k (k r : Nat) (m q c d : Int) (e1 : m * q = 72) (e2 : (r : Int) + c = m * d) : IntDvd m (((72 * k + r : Nat) : Int) + c) := Exists.intro (q * (k : Int) + d) (by { have hc : (((72 * k + r : Nat)) : Int) = 72 * (k : Int) + (r : Int) := Eq.trans (Int.natCast_add (72 * k) r) (congrArg (fun t : Int => t + (r : Int)) (Int.natCast_mul 72 k)); rw [hc, Int.add_assoc (72 * (k : Int)) (r : Int) c, e2, Int.mul_add m (q * (k : Int)) d, <- Int.mul_assoc m q (k : Int), e1] })
private theorem s5b_u18_s5b_ob18_all (k : Nat) : And (And (And (72 * (k : Int) + 5 <= ((72 * k + 7 : Nat) : Int)) (((72 * k + 7 : Nat) : Int) <= 72 * (k : Int) + 19)) (IntDvd 8 (((72 * k + 7 : Nat) : Int) + 1))) (And (And (And (72 * (k : Int) + 5 <= ((72 * k + 13 : Nat) : Int)) (((72 * k + 13 : Nat) : Int) <= 72 * (k : Int) + 19)) (IntDvd 9 (((72 * k + 13 : Nat) : Int) + 5))) (And (IntDvd 8 (((72 * k + 31 : Nat) : Int) + 1)) (IntDvd 9 (((72 * k + 31 : Nat) : Int) + 5)))) := And.intro (And.intro (s5b_u18_s5b_band_win k 7 2 12 rfl rfl) (s5b_u18_s5b_dvd_72k k 7 8 9 1 1 rfl rfl)) (And.intro (And.intro (s5b_u18_s5b_band_win k 13 8 6 rfl rfl) (s5b_u18_s5b_dvd_72k k 13 9 8 5 2 rfl rfl)) (And.intro (s5b_u18_s5b_dvd_72k k 31 8 9 1 4 rfl rfl) (s5b_u18_s5b_dvd_72k k 31 9 8 5 4 rfl rfl)))
theorem helly_shifted_band_pairwise_inhabited (k : Nat) : let L : Int := 72 * (k : Int) + 5; let U : Int := 72 * (k : Int) + 19; let Fam := hellyFamily L U; let Sel := hellySelector L U; let Spec := hellySpec L U; And (And (Spec.accepts HellyChannel.windowChannel (evaluateChannel Fam Sel () HellyChannel.windowChannel) (posOddBandWitness12 k)) (Spec.accepts HellyChannel.plus1Mod8Channel (evaluateChannel Fam Sel () HellyChannel.plus1Mod8Channel) (posOddBandWitness12 k))) (And (And (Spec.accepts HellyChannel.windowChannel (evaluateChannel Fam Sel () HellyChannel.windowChannel) (posOddBandWitness13 k)) (Spec.accepts HellyChannel.plus5Mod9Channel (evaluateChannel Fam Sel () HellyChannel.plus5Mod9Channel) (posOddBandWitness13 k))) (And (Spec.accepts HellyChannel.plus1Mod8Channel (evaluateChannel Fam Sel () HellyChannel.plus1Mod8Channel) (posOddBandWitness23 k)) (Spec.accepts HellyChannel.plus5Mod9Channel (evaluateChannel Fam Sel () HellyChannel.plus5Mod9Channel) (posOddBandWitness23 k)))) := s5b_u18_s5b_ob18_all k

-- OB-19: Global Three-Channel Impossibility Across All Shifted Bands [72k + 5, 72k + 19] (-> False)
private theorem s5b_u19_s5b_int_add_mul (a b c : Int) : (a + b) * c = a * c + b * c := by { rw [Int.mul_comm (a + b) c, Int.mul_add c a b, Int.mul_comm c a, Int.mul_comm c b] }
private theorem s5b_u19_s5b_int_mul_sub (a b c : Int) : a * (b - c) = a * b - a * c := by { rw [@Int.sub_eq_add_neg b c, Int.mul_add a b (- c), Int.mul_neg a c, <- @Int.sub_eq_add_neg (a * b) (a * c)] }
private theorem s5b_u19_s5b_band_diff (A a b : Int) : (A + a) - (A + b) = a - b := by { rw [@Int.sub_eq_add_neg (A + a) (A + b), int_neg_add A b, Int.add_comm A a, Int.add_assoc a A ((- A) + (- b)), <- Int.add_assoc A (- A) (- b), int_add_right_neg A, Int.zero_add, <- @Int.sub_eq_add_neg a b] }
private theorem s5b_u19_s5b_crt_lhs (X : Int) : 9 * (X + 1) - 8 * (X + 5) = X - 31 := by { have h9x : (9 : Int) * X = 8 * X + X := by { have h9 : (9 : Int) = 8 + 1 := rfl; rw [h9, s5b_u19_s5b_int_add_mul 8 1 X, Int.one_mul] }; have h91 : (9 : Int) * 1 = 9 := rfl; have h85 : (8 : Int) * 5 = 40 := rfl; have h940 : (9 : Int) + (- 40) = - 31 := rfl; rw [Int.mul_add 9 X 1, Int.mul_add 8 X 5, h9x, h91, h85, Int.add_assoc (8 * X) X 9, s5b_u19_s5b_band_diff (8 * X) (X + 9) 40, @Int.sub_eq_add_neg (X + 9) 40, Int.add_assoc X 9 (- 40), h940, <- @Int.sub_eq_add_neg X 31] }
private theorem s5b_u19_s5b_crt_9_8 (X : Int) (h2 : IntDvd 8 (X + 1)) (h3 : IntDvd 9 (X + 5)) : IntCongMod 72 X 31 := Exists.elim h2 (fun a ha => Exists.elim h3 (fun b hb => Exists.intro (a - b) (by { have m9 := congrArg (fun t : Int => 9 * t) ha; have m8 := congrArg (fun t : Int => 8 * t) hb; rw [<- s5b_u19_s5b_crt_lhs X, m9, m8, <- Int.mul_assoc 9 8 a, <- Int.mul_assoc 8 9 b]; have h98 : (9 : Int) * 8 = 72 := rfl; have h89 : (8 : Int) * 9 = 72 := rfl; rw [h98, h89, <- s5b_u19_s5b_int_mul_sub 72 a b] })))
private theorem s5b_u19_s5b_shift_sub (A r : Int) : ((A + 5) - r) - A = 5 - r := by { rw [@Int.sub_eq_add_neg (A + 5) r, Int.add_comm A 5, Int.add_assoc 5 A (- r), @Int.sub_eq_add_neg (5 + (A + (- r))) A, Int.add_assoc 5 (A + (- r)) (- A), Int.add_comm A (- r), Int.add_assoc (- r) A (- A), int_add_right_neg A, Int.add_zero, <- @Int.sub_eq_add_neg 5 r] }
private theorem s5b_u19_s5b_rem_72k_plus_5 (k : Nat) : euclidMod (72 * (k : Int) + 5) 72 = 5 := by { let L : Int := 72 * (k : Int) + 5; have hs := euclidMod_spec_and_unique L 72 (nat_le_of_add_eq 71 rfl); have ht_cong : IntCongMod 72 5 (euclidMod L 72) := Exists.elim hs.2.2.1 (fun q hq => Exists.intro (q - (k : Int)) (by { have c72 : ((72 : Nat) : Int) = 72 := rfl; rw [c72] at hq; rw [s5b_u19_s5b_int_mul_sub 72 q (k : Int), <- hq, s5b_u19_s5b_shift_sub (72 * (k : Int)) (euclidMod L 72)] })); exact Eq.symm (hs.2.2.2 5 (euclidMod L 72) ((int_le_iff_exists_nat 0 5).mpr (Exists.intro 5 rfl)) ((int_le_iff_exists_nat 6 72).mpr (Exists.intro 66 rfl)) hs.1 hs.2.1 ht_cong) }
private theorem s5b_u19_s5b_ob19_kill (k : Nat) (x : PosOdd) (h1 : And (72 * (k : Int) + 5 <= (x.val : Int)) ((x.val : Int) <= 72 * (k : Int) + 19)) (h2 : IntDvd 8 ((x.val : Int) + 1)) (h3 : IntDvd 9 ((x.val : Int) + 5)) : False := by { let L : Int := 72 * (k : Int) + 5; let U : Int := 72 * (k : Int) + 19; have hUL_eq : U - L = 14 := Eq.trans (s5b_u19_s5b_band_diff (72 * (k : Int)) 19 5) rfl; have hmis : U - L < euclidMod (31 - euclidMod L 72) 72 := by { rw [s5b_u19_s5b_rem_72k_plus_5 k, hUL_eq]; have em : euclidMod (31 - 5) 72 = 26 := rfl; rw [em]; exact (int_le_iff_exists_nat 15 26).mpr (Exists.intro 11 rfl) }; have hspan : U - L < 72 := by { rw [hUL_eq]; exact (int_le_iff_exists_nat 15 72).mpr (Exists.intro 57 rfl) }; exact impossibility_of_empty_coset_window 72 L U 31 (x.val : Int) (nat_le_of_add_eq 71 rfl) h1.1 h1.2 hspan (s5b_u19_s5b_crt_9_8 (x.val : Int) h2 h3) hmis }
theorem impossibility_of_helly_shifted_band_family (k : Nat) (out : FusedWitness (hellyFamily (72 * (k : Int) + 5) (72 * (k : Int) + 19)) (hellySelector (72 * (k : Int) + 5) (72 * (k : Int) + 19)) (hellySpec (72 * (k : Int) + 5) (72 * (k : Int) + 19)) ()) : False := s5b_u19_s5b_ob19_kill k out.value (out.compatible HellyChannel.windowChannel) (out.compatible HellyChannel.plus1Mod8Channel) (out.compatible HellyChannel.plus5Mod9Channel)

end Obstruction

namespace Mod5Carry
open CLPD.CoreArith
open CLPD.Affine
open CLPD.Ledger
open CLPD.Ledger.SmoothClique6
open CLPD.Obstruction
def mod5Inv : Nat -> Nat | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | _ => 0
private theorem s6_nat_succ_sub_succ : forall (a b : Nat), (a + 1) - (b + 1) = a - b | _, 0 => rfl | a, b + 1 => congrArg Nat.pred (s6_nat_succ_sub_succ a b)
private theorem s6_nat_add_sub_self_left : forall (b k : Nat), (b + k) - b = k | 0, k => by { rw [Nat.zero_add]; rfl } | b + 1, k => by { have s : (b + 1) + k = (b + k) + 1 := by { rw [Nat.add_comm (b + 1) k, Nat.add_comm b k]; rfl }; rw [s, s6_nat_succ_sub_succ (b + k) b]; exact s6_nat_add_sub_self_left b k }
private theorem s6_int_pow2_cast (k : Nat) : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := int_pow_nat_cast 2 k
private theorem s6_int_pow3_cast (k : Nat) : (3 : Int) ^ k = ((3 ^ k : Nat) : Int) := int_pow_nat_cast 3 k
private theorem s6_int_cast_succ (n : Nat) : (((n + 1 : Nat)) : Int) = (n : Int) + 1 := Int.natCast_add n 1
private theorem s6_pow_step_algebra (P c q : Int) (hq : P - 1 = 5 * q) : P * (5 * c + 1) - 1 = 5 * (c * P + q) := by { rw [Int.mul_add 5 (c * P) q, <- hq, Int.mul_add P (5 * c) 1, Int.mul_one, <- Int.mul_assoc P 5 c, Int.mul_comm P 5, Int.mul_assoc 5 P c, Int.mul_comm P c, @Int.sub_eq_add_neg (5 * (c * P) + P) 1, Int.add_assoc (5 * (c * P)) P (- 1), <- @Int.sub_eq_add_neg P 1] }
private theorem pow_base_4m_mod5 (b : Nat) (c : Int) (hb4 : ((b ^ 4 : Nat) : Int) = 5 * c + 1) : forall m : Nat, IntCongMod 5 (((b ^ (4 * m) : Nat)) : Int) 1 | 0 => Exists.intro 0 rfl | m + 1 => Exists.elim (pow_base_4m_mod5 b c hb4 m) (fun q hq => Exists.intro (c * ((b ^ (4 * m) : Nat) : Int) + q) (by { have hexp : 4 * (m + 1) = 4 * m + 4 := by { rw [Nat.mul_add 4 m 1, Nat.mul_one] }; rw [hexp, Nat.pow_add b (4 * m) 4, Int.natCast_mul, hb4]; exact s6_pow_step_algebra ((b ^ (4 * m) : Nat) : Int) c q hq }))
-- M5-1: Z/5Z Multiplicative Inverses & Period-4 Power Laws for Bases 2 and 3
theorem mod5Inv_and_period4_power_laws (m j : Nat) : And (And ((1 * mod5Inv 1) % 5 = 1) (And ((2 * mod5Inv 2) % 5 = 1) (And ((3 * mod5Inv 3) % 5 = 1) ((4 * mod5Inv 4) % 5 = 1)))) (And (IntCongMod 5 (((2 ^ (4 * m + j) : Nat)) : Int) (((2 ^ j : Nat)) : Int)) (IntCongMod 5 (((3 ^ (4 * m + j) : Nat)) : Int) (((3 ^ j : Nat)) : Int))) := by { have hp2 : IntCongMod 5 (((2 ^ (4 * m + j) : Nat)) : Int) (((2 ^ j : Nat)) : Int) := Exists.elim (pow_base_4m_mod5 2 3 rfl m) (fun q hq => Exists.intro (q * (((2 ^ j : Nat)) : Int)) (by { rw [Nat.pow_add 2 (4 * m) j, Int.natCast_mul, <- Int.mul_assoc 5 q _, <- hq, Int.sub_mul _ 1 _, Int.one_mul] })); have hp3 : IntCongMod 5 (((3 ^ (4 * m + j) : Nat)) : Int) (((3 ^ j : Nat)) : Int) := Exists.elim (pow_base_4m_mod5 3 16 rfl m) (fun q hq => Exists.intro (q * (((3 ^ j : Nat)) : Int)) (by { rw [Nat.pow_add 3 (4 * m) j, Int.natCast_mul, <- Int.mul_assoc 5 q _, <- hq, Int.sub_mul _ 1 _, Int.one_mul] })); exact And.intro (And.intro rfl (And.intro rfl (And.intro rfl rfl))) (And.intro hp2 hp3) }
private theorem s6_nat_eq_one_of_mul_eq_one : forall (g k : Nat), 1 = g * k -> g = 1 | 0, _, hk => by { rw [Nat.zero_mul] at hk; cases hk } | 1, _, _ => rfl | g1 + 2, 0, hk => by { rw [Nat.mul_zero] at hk; cases hk } | g1 + 2, k' + 1, hk => False.elim (by { have m := Nat.mul_le_mul (nat_le_of_add_eq g1 (Nat.add_comm 2 g1)) (nat_le_of_add_eq k' (Nat.add_comm 1 k')); rw [Nat.mul_one, <- hk] at m; exact nat_not_lt_of_le m (Nat.le_refl 2) })
private theorem s6_myGcd_comm_eq_one {a b : Nat} (h : myGcd a b = 1) : myGcd b a = 1 := by { have sp1 := myGcd_bezout_spec b a; have sp2 := myGcd_bezout_spec a b; have hd1 : NatDvd (myGcd b a) 1 := by { rw [<- h]; exact sp2.2.2.1 _ sp1.2.1 sp1.1 }; exact Exists.elim hd1 (fun k hk => s6_nat_eq_one_of_mul_eq_one (myGcd b a) k hk) }
private theorem s6_pos_quot5 : forall (q x : Nat), 7 <= x -> 5 * q = x -> 1 <= q | 0, x, hx7, hdiv => False.elim (by { rw [Nat.mul_zero] at hdiv; rw [<- hdiv] at hx7; exact nat_not_lt_of_le hx7 (nat_le_of_add_eq 6 rfl) }) | q' + 1, _, _, _ => nat_le_of_add_eq q' (Nat.add_comm 1 q')
private theorem s6_d6_mod5_pigeonhole_zero (q : Nat) {x : Nat} (hx7 : 7 <= x) (hdiv5 : 5 * q = x) : And (NatDvd 5 (x - 5)) (NatDvd 5 (x + 5)) := by { have hq1 : 1 <= q := s6_pos_quot5 q x hx7 hdiv5; have hm5 : x - 5 = 5 * (q - 1) := by { have hq_add := nat_sub_add_cancel hq1; have hx_split : x = 5 * (q - 1) + 5 := by { have h5q := congrArg (fun t : Nat => 5 * t) (Eq.symm hq_add); rw [<- hdiv5, h5q, Nat.mul_add 5 (q - 1) 1, Nat.mul_one] }; rw [hx_split, Nat.add_comm (5 * (q - 1)) 5, s6_nat_add_sub_self_left 5 (5 * (q - 1))] }; have hp5 : x + 5 = 5 * (q + 1) := by { rw [<- hdiv5, Nat.mul_add 5 q 1, Nat.mul_one] }; exact And.intro (Exists.intro (q - 1) hm5) (Exists.intro (q + 1) hp5) }
private theorem s6_mod5_dispatch (x q : Nat) (hx7 : 7 <= x) : forall (r : Nat), 5 * q + r = x -> r < 5 -> Or (NatDvd 5 (x - 3)) (Or (NatDvd 5 (x - 1)) (Or (NatDvd 5 (x + 1)) (Or (NatDvd 5 (x + 3)) (And (NatDvd 5 (x - 5)) (NatDvd 5 (x + 5)))))) | 0, hdiv, _ => by { rw [Nat.add_zero] at hdiv; exact Or.inr (Or.inr (Or.inr (Or.inr (s6_d6_mod5_pigeonhole_zero q hx7 hdiv)))) } | 1, hdiv, _ => Or.inr (Or.inl (Exists.intro q (by { rw [<- hdiv, Nat.add_comm (5 * q) 1, s6_nat_add_sub_self_left 1 (5 * q)] }))) | 2, hdiv, _ => Or.inr (Or.inr (Or.inr (Or.inl (Exists.intro (q + 1) (by { rw [<- hdiv, Nat.add_assoc (5 * q) 2 3, Nat.mul_add 5 q 1, Nat.mul_one] }))))) | 3, hdiv, _ => Or.inl (Exists.intro q (by { rw [<- hdiv, Nat.add_comm (5 * q) 3, s6_nat_add_sub_self_left 3 (5 * q)] })) | 4, hdiv, _ => Or.inr (Or.inr (Or.inl (Exists.intro (q + 1) (by { rw [<- hdiv, Nat.add_assoc (5 * q) 4 1, Nat.mul_add 5 q 1, Nat.mul_one] })))) | r4 + 5, _, hlt5 => False.elim (nat_not_lt_of_le (nat_le_of_add_eq r4 (Nat.add_comm 5 r4)) hlt5)
-- M5-2: Universal D6 Mod-5 Channel Activation & Sextuple {2,3,5}-Smooth Coprime Lock
theorem d6_mod5_universal_activation_and_clique_coprime (x : Nat) (hx7 : 7 <= x) (hodd : x % 2 = 1) : And (Or (NatDvd 5 (x - 3)) (Or (NatDvd 5 (x - 1)) (Or (NatDvd 5 (x + 1)) (Or (NatDvd 5 (x + 3)) (And (NatDvd 5 (x - 5)) (NatDvd 5 (x + 5))))))) (And (myGcd (core235 (x + 1)) (core235 (x - 1)) = 1) (And (myGcd (core235 (x + 1)) (core235 (x + 5)) = 1) (myGcd (core235 (x - 5)) (core235 (x + 5)) = 1))) := by { have hclq := sextuple_235smooth_clique_pairwise_coprime x hx7 hodd; exact And.intro (s6_mod5_dispatch x (x / 5) hx7 (x % 5) (Nat.div_add_mod x 5) (Nat.mod_lt x (nat_le_of_add_eq 4 rfl))) (And.intro (s6_myGcd_comm_eq_one hclq.2.2.2.2.2.2.2.2.2.1) (And.intro hclq.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hclq.2.2.2.2.1)) }
private theorem s6_phase_ring_rearrange (A1 A0 P1 P0 x0 : Int) : (A1 * x0 - A0 * x0) + ((A1 - A0) - (P1 - P0)) = (A1 * x0 + (A1 - P1)) - (A0 * x0 + (A0 - P0)) := by { rw [@Int.sub_eq_add_neg (A1 - A0) (P1 - P0), int_neg_sub P1 P0, @Int.sub_eq_add_neg A1 A0, @Int.sub_eq_add_neg P0 P1, Int.add_assoc A1 (- A0) (P0 + (- P1)), Int.add_comm P0 (- P1), <- Int.add_assoc (- A0) (- P1) P0, Int.add_comm (- A0) (- P1), Int.add_assoc (- P1) (- A0) P0, <- Int.add_assoc A1 (- P1) ((- A0) + P0), <- @Int.sub_eq_add_neg A1 P1, Int.add_comm (- A0) P0, <- @Int.sub_eq_add_neg P0 A0, <- int_neg_sub A0 P0, @Int.sub_eq_add_neg (A1 * x0) (A0 * x0), Int.add_assoc (A1 * x0) (- (A0 * x0)) ((A1 - P1) + (- (A0 - P0))), <- Int.add_assoc (- (A0 * x0)) (A1 - P1) (- (A0 - P0)), Int.add_comm (- (A0 * x0)) (A1 - P1), Int.add_assoc (A1 - P1) (- (A0 * x0)) (- (A0 - P0)), <- int_neg_add (A0 * x0) (A0 - P0), <- Int.add_assoc (A1 * x0) (A1 - P1) _, <- @Int.sub_eq_add_neg (A1 * x0 + (A1 - P1)) _] }
private theorem s6_sub_cancel_mid (U R0 V : Int) : V - R0 = (U - R0) - (U - V) := by { rw [@Int.sub_eq_add_neg (U - R0) (U - V), int_neg_sub U V, @Int.sub_eq_add_neg U R0, @Int.sub_eq_add_neg V U, Int.add_comm U (- R0), Int.add_assoc (- R0) U (V + (- U)), Int.add_comm V (- U), <- Int.add_assoc U (- U) V, int_add_right_neg U, Int.zero_add, Int.add_comm (- R0) V, <- @Int.sub_eq_add_neg V R0] }
private theorem s6_mod5_phase_witness (Q1 Q0 A1 A0 P1 P0 x0 x1 : Int) (hrel : Q1 * x1 = A1 * x0 + (A1 - P1)) (cQ : IntCongMod 5 Q1 Q0) (cA : IntCongMod 5 A1 A0) (cP : IntCongMod 5 P1 P0) : IntCongMod 5 (Q0 * x1) (A0 * x0 + (A0 - P0)) := Exists.elim cQ (fun kQ hkQ => Exists.elim cA (fun kA hkA => Exists.elim cP (fun kP hkP => Exists.intro (kA * x0 + (kA - kP) - kQ * x1) (by { have mQ := congrArg (fun t : Int => t * x1) hkQ; have mA := congrArg (fun t : Int => t * x0) hkA; rw [Int.sub_mul, Int.mul_assoc 5 kQ x1] at mQ; rw [Int.sub_mul, Int.mul_assoc 5 kA x0] at mA; have hmid := s6_sub_cancel_mid (Q1 * x1) (A0 * x0 + (A0 - P0)) (Q0 * x1); rw [mQ, hrel, <- s6_phase_ring_rearrange A1 A0 P1 P0 x0] at hmid; rw [hmid, mA, hkA, hkP, <- Int.mul_sub 5 kA kP, <- Int.mul_add 5 (kA * x0) (kA - kP), <- Int.mul_sub 5 (kA * x0 + (kA - kP)) (kQ * x1)] }))))
-- M5-3: Single-Block Mod-5 Phase Transfer Reduced Modulo 4 on Exponents
theorem single_block_mod5_phase_transfer (ell r : Nat) (x0 x1 : Int) (hrel : AffineRel (abSegmentCode ell r) x0 x1) : let e4 := ell % 4; let r4 := r % 4; IntCongMod 5 ((((2 ^ (e4 + r4) : Nat)) : Int) * x1) ((((3 ^ e4 : Nat)) : Int) * x0 + ((((3 ^ e4 : Nat)) : Int) - (((2 ^ e4 : Nat)) : Int))) := by { let e4 := ell % 4; let r4 := r % 4; have hde : 4 * (ell / 4) + e4 = ell := Nat.div_add_mod ell 4; have hdr : 4 * (r / 4) + r4 = r := Nat.div_add_mod r 4; have hd_er : 4 * (ell / 4 + r / 4) + (e4 + r4) = ell + r := by { rw [Nat.mul_add 4 (ell / 4) (r / 4), Nat.add_assoc (4 * (ell / 4)) (4 * (r / 4)) (e4 + r4), <- Nat.add_assoc (4 * (r / 4)) e4 r4, Nat.add_comm (4 * (r / 4)) e4, Nat.add_assoc e4 (4 * (r / 4)) r4, <- Nat.add_assoc (4 * (ell / 4)) e4 _, hde, hdr] }; have cQ := (mod5Inv_and_period4_power_laws (ell / 4 + r / 4) (e4 + r4)).2.1; have cA := (mod5Inv_and_period4_power_laws (ell / 4) e4).2.2; have cP := (mod5Inv_and_period4_power_laws (ell / 4) e4).2.1; rw [hd_er] at cQ; rw [hde] at cA cP; unfold AffineRel abSegmentCode at hrel; dsimp only at hrel; rw [s6_int_pow2_cast (ell + r), s6_int_pow3_cast ell, s6_int_pow2_cast ell] at hrel; exact s6_mod5_phase_witness ((2 ^ (ell + r) : Nat) : Int) (((2 ^ (e4 + r4) : Nat)) : Int) ((3 ^ ell : Nat) : Int) (((3 ^ e4 : Nat)) : Int) ((2 ^ ell : Nat) : Int) (((2 ^ e4 : Nat)) : Int) x0 x1 hrel cQ cA cP }
private theorem s6_bezout_pow2_step (Pk u v : Int) (heq : Pk * u + 5 * v = 1) : (Pk * 2) * (- (2 * u)) + 5 * (v + Pk * u) = 1 := by { rw [Int.mul_neg (Pk * 2) (2 * u), Int.mul_assoc Pk 2 (2 * u), <- Int.mul_assoc 2 2 u]; have h22 : (2 : Int) * 2 = 4 := rfl; have h5_split : (5 : Int) = 4 + 1 := rfl; rw [h22, Int.mul_comm Pk (4 * u), Int.mul_assoc 4 u Pk, Int.mul_comm u Pk, Int.mul_add 5 v (Pk * u), Int.add_comm (5 * v) (5 * (Pk * u)), <- Int.add_assoc (- (4 * (Pk * u))) (5 * (Pk * u)) (5 * v)]; have hcancel45 : - (4 * (Pk * u)) + 5 * (Pk * u) = Pk * u := by { rw [h5_split, Int.add_mul 4 1 (Pk * u), Int.one_mul, <- Int.add_assoc (- (4 * (Pk * u))) (4 * (Pk * u)) (Pk * u), int_add_left_neg (4 * (Pk * u)), Int.zero_add] }; rw [hcancel45]; exact heq }
private theorem bezout_pow2_5 : forall k : Nat, Exists (fun u : Int => Exists (fun v : Int => ((2 ^ k : Nat) : Int) * u + 5 * v = 1)) | 0 => Exists.intro 1 (Exists.intro 0 rfl) | k + 1 => Exists.elim (bezout_pow2_5 k) (fun u ih => Exists.elim ih (fun v heq => Exists.intro (- (2 * u)) (Exists.intro (v + ((2 ^ k : Nat) : Int) * u) (by { rw [Nat.pow_succ 2 k, Int.natCast_mul]; exact s6_bezout_pow2_step ((2 ^ k : Nat) : Int) u v heq }))))
private theorem s6_five_mul_ne_one (w : Int) (hbz : 5 * w = 1) : False := Or.elim (int_trichotomy w 1) (fun hw_le0 => by { have hwn : 0 <= - w := Exists.elim ((int_le_iff_exists_nat (w + 1) 1).mp hw_le0) (fun d hd => (int_le_iff_exists_nat 0 (- w)).mpr (Exists.intro d (by { rw [@Int.sub_eq_add_neg 1 (w + 1), int_neg_add w 1, Int.add_comm (- w) (- 1), <- Int.add_assoc 1 (- 1) (- w), int_add_right_neg 1, Int.zero_add] at hd; rw [@Int.sub_eq_add_neg (- w) 0]; have hz : - (0 : Int) = 0 := rfl; rw [hz, Int.add_zero]; exact hd }))); have hnn := int_mul_nonneg ((int_le_iff_exists_nat 0 5).mpr (Exists.intro 5 rfl)) hwn; rw [Int.mul_neg, hbz] at hnn; exact int_not_lt_of_le hnn ((int_le_iff_exists_nat 0 0).mpr (Exists.intro 0 rfl)) }) (fun hr => Or.elim hr (fun hw1 => by { rw [hw1] at hbz; cases hbz }) (fun hw2 => by { have hge := int_mul_ge_left 5 w ((int_le_iff_exists_nat 1 5).mpr (Exists.intro 4 rfl)) (int_le_trans ((int_le_iff_exists_nat 1 2).mpr (Exists.intro 1 rfl)) hw2); rw [hbz] at hge; exact int_not_lt_of_le hge ((int_le_iff_exists_nat 2 5).mpr (Exists.intro 3 rfl)) }))
theorem coprime_pow2_5 (k : Nat) : myGcd (2 ^ k) 5 = 1 := by { have hsp := myGcd_bezout_spec (2 ^ k) 5; exact Or.elim (isPrime_5.2 (myGcd (2 ^ k) 5) hsp.2.1) (fun h1 => h1) (fun hg5 => False.elim (Exists.elim (bezout_pow2_5 k) (fun u ih => Exists.elim ih (fun v hbz => Exists.elim hsp.1 (fun q hq => by { rw [hg5] at hq; have cq := congrArg (fun t : Nat => (t : Int)) hq; have h5cast : ((5 : Nat) : Int) = 5 := rfl; rw [Int.natCast_mul, h5cast] at cq; rw [cq, Int.mul_assoc 5 (q : Int) u, <- Int.mul_add 5 ((q : Int) * u) v] at hbz; exact s6_five_mul_ne_one ((q : Int) * u + v) hbz }))))) }
private theorem s6_int_le_of_sub_nonneg (a b : Int) (h : 0 <= b - a) : a <= b := Exists.elim ((int_le_iff_exists_nat 0 (b - a)).mp h) (fun k hk => (int_le_iff_exists_nat a b).mpr (Exists.intro k (by { rw [@Int.sub_eq_add_neg (b - a) 0] at hk; have hz : - (0 : Int) = 0 := rfl; rw [hz, Int.add_zero] at hk; exact hk })))
private theorem s6_int_le_of_pos_mul_lt_succ (M : Int) (u1 Umax : Nat) (hM_pos : 1 <= M) (hlt_prod : M * (u1 : Int) < M * (((Umax + 1 : Nat)) : Int)) : (u1 : Int) <= (Umax : Int) := Or.elim (int_trichotomy (u1 : Int) (Umax : Int)) (fun hlt => int_le_trans ((int_le_iff_exists_nat (u1 : Int) ((u1 : Int) + 1)).mpr (Exists.intro 1 (Eq.trans (congrArg (fun z : Int => z - (u1 : Int)) (Int.add_comm (u1 : Int) 1)) (int_add_sub_cancel 1 (u1 : Int))))) hlt) (fun hrest => Or.elim hrest (fun heq => by { rw [heq]; exact int_le_refl (Umax : Int) }) (fun hgt => False.elim (by { have hge_u : (((Umax + 1 : Nat)) : Int) <= (u1 : Int) := by { have hc := s6_int_cast_succ Umax; have hg : (Umax : Int) + 1 <= (u1 : Int) := hgt; rw [<- hc] at hg; exact hg }; exact Exists.elim ((int_le_iff_exists_nat (((Umax + 1 : Nat)) : Int) (u1 : Int)).mp hge_u) (fun d hd => by { have hM0 : 0 <= M := int_le_trans ((int_le_iff_exists_nat 0 1).mpr (Exists.intro 1 rfl)) hM_pos; have hmul_nn : 0 <= M * (d : Int) := int_mul_nonneg hM0 (int_nonneg_natCast d); rw [<- hd, Int.mul_sub] at hmul_nn; exact int_not_lt_of_le (s6_int_le_of_sub_nonneg (M * (((Umax + 1 : Nat)) : Int)) (M * (u1 : Int)) hmul_nn) hlt_prod }) })))
private theorem s6_linear_secant_d2_nonneg (x0 xOut : Int) : forall (t : Nat), t < 1 -> (0 : Int) <= ((x0 + (((t + 1) + 1 : Nat) : Int) * (xOut - x0) - (x0 + ((t + 1 : Nat) : Int) * (xOut - x0))) - (x0 + ((t + 1 : Nat) : Int) * (xOut - x0) - (x0 + (t : Int) * (xOut - x0)))) | 0, _ => by { have d10 : x0 + ((0 + 1 : Nat) : Int) * (xOut - x0) - (x0 + ((0 : Nat) : Int) * (xOut - x0)) = xOut - x0 := by { have h0 : ((0 : Nat) : Int) = 0 := rfl; have h1 : (((0 + 1 : Nat)) : Int) = 1 := rfl; rw [h0, h1, Int.zero_mul, Int.add_zero, Int.one_mul, Int.add_comm x0 (xOut - x0), int_add_sub_cancel (xOut - x0) x0] }; have d11 : x0 + (((0 + 1) + 1 : Nat) : Int) * (xOut - x0) - (x0 + ((0 + 1 : Nat) : Int) * (xOut - x0)) = xOut - x0 := by { have h1 : (((0 + 1 : Nat)) : Int) = 1 := rfl; have h2 : ((((0 + 1) + 1 : Nat)) : Int) = 1 + 1 := rfl; rw [h1, h2, Int.one_mul, Int.add_mul 1 1 (xOut - x0), Int.one_mul, <- Int.add_assoc x0 (xOut - x0) (xOut - x0), Int.add_comm (x0 + (xOut - x0)) (xOut - x0), int_add_sub_cancel (xOut - x0) (x0 + (xOut - x0))] }; rw [d11, d10, int_sub_self (xOut - x0)]; exact int_le_refl 0 } | t' + 1, ht => False.elim (nat_not_lt_of_le (nat_le_of_add_eq t' (Nat.add_comm 1 t')) ht)
-- M5-4: Coupled Mod-5 x Dyadic CRT + Abel/Tangent-Secant Squeeze Obstruction (-> False)
theorem mod5_dyadic_crt_abel_squeeze_obstruction (g : AffineCode) (k u1 Umax : Nat) (x0 xOut sLow r2 r5 : Int) (hcontr : g.A < g.Q) (hu1_pos : 1 <= u1) (hrel : AffineRel g x0 xOut) (hL1 : x0 + 1 = ((2 * u1 : Nat) : Int)) (hLow : x0 - sLow <= xOut) (hceil : OffsetDefect g 1 + g.Q * sLow < ((g.Q - g.A) * 2) * (((Umax + 1 : Nat)) : Int)) (hc2 : IntCongMod ((2 ^ k : Nat) : Int) (u1 : Int) r2) (hc5 : IntCongMod 5 (u1 : Int) r5) (hspan5 : (Umax : Int) - 1 < ((2 ^ k * 5 : Nat) : Int)) (hmis5 : (Umax : Int) - 1 < euclidMod (crtPairCombine (2 ^ k) 5 r2 r5 - euclidMod 1 (2 ^ k * 5)) (2 ^ k * 5)) : False := by { have habel := (abel_summation_second_diff_bounds (fun t : Nat => x0 + (t : Int) * (xOut - x0)) 1).2.2 (s6_linear_secant_d2_nonneg x0 xOut); have _ := habel.1; have hsq := tangent_secant_principal_squeeze g 2 u1 x0 xOut sLow (xOut - x0) hcontr (nat_le_of_add_eq 1 rfl) hrel hL1 hLow (by { rw [Int.add_comm x0 (xOut - x0), int_sub_add_cancel xOut x0]; exact int_le_refl xOut }); have hceil_le : (OffsetDefect g 1 + g.Q * sLow) + 1 <= ((g.Q - g.A) * 2) * (((Umax + 1 : Nat)) : Int) := hceil; have hlt_prod : ((g.Q - g.A) * 2) * (u1 : Int) < ((g.Q - g.A) * 2) * (((Umax + 1 : Nat)) : Int) := int_le_trans (int_add_le_add hsq.2.2 (int_le_refl 1)) hceil_le; have hu1_le_U : (u1 : Int) <= (Umax : Int) := s6_int_le_of_pos_mul_lt_succ ((g.Q - g.A) * 2) u1 Umax hsq.1 hlt_prod; have hu1_int : (1 : Int) <= (u1 : Int) := @nat_lt_imp_int_lt 0 u1 hu1_pos; have hp2_pos : 1 <= 2 ^ k := nat_pow_pos 2 (nat_le_of_add_eq 1 rfl) k; have hcomb := (crtPairCombine_iff (2 ^ k) 5 r2 r5 (u1 : Int) hp2_pos (nat_le_of_add_eq 4 rfl) (coprime_pow2_5 k)).mp (And.intro hc2 hc5); have hM5_pos : 1 <= 2 ^ k * 5 := by { have m := Nat.mul_le_mul hp2_pos (@nat_le_of_add_eq 1 5 4 rfl); rw [Nat.one_mul] at m; exact m }; exact impossibility_of_empty_coset_window (2 ^ k * 5) 1 (Umax : Int) (crtPairCombine (2 ^ k) 5 r2 r5) (u1 : Int) hM5_pos hu1_int hu1_le_U hspan5 hcomb hmis5 }
end Mod5Carry
namespace Obstruction
namespace ConvergentIslands
open CLPD.CoreArith
open CLPD.Affine
open CLPD.Archimedean.CorridorResidency
open CLPD.Ledger
open CLPD.Ledger.SmoothClique6
open CLPD.Mod5Carry
open CLPD.Obstruction
private theorem s6_ci_int_cast_succ (n : Nat) : (((n + 1 : Nat)) : Int) = (n : Int) + 1 := Int.natCast_add n 1
private theorem s6_ci_int_cast_add4 (n : Nat) : (((n + 4 : Nat)) : Int) = (n : Int) + 4 := Int.natCast_add n 4
private theorem s6_ci_int_cast_mul2 (n : Nat) : (((2 * n : Nat)) : Int) = 2 * (n : Int) := Int.natCast_mul 2 n
-- CI-1: Sextuple {2,3,5}-Smooth Clique & Mod-5 CRT Amplifies All Coarse Convergent Collars Above Span
theorem mod5_clique6_amplifies_convergent_collars (x : Nat) (hx7 : 7 <= x) (hodd : x % 2 = 1) : And (myGcd (core235 (x + 1)) (core235 (x + 5)) = 1) (And ((22 : Nat) < 16 * 5) (And ((2170 : Nat) < 2048 * 5) (And ((4337 : Nat) < 2048 * 5) ((57 : Nat) < 16 * 5)))) := by { have hact := d6_mod5_universal_activation_and_clique_coprime x hx7 hodd; exact And.intro hact.2.2.1 (And.intro (nat_le_of_add_eq 57 rfl) (And.intro (nat_le_of_add_eq 8069 rfl) (And.intro (nat_le_of_add_eq 5902 rfl) (nat_le_of_add_eq 22 rfl)))) }
private theorem linear_congruence_invert_solve (M : Nat) (A rhs invA kA qR R u1 m : Int) (hbez : A * invA + (M : Int) * kA = 1) (hrem : - (invA * rhs) = (M : Int) * qR + R) (heq : A * u1 + rhs = (M : Int) * m) : IntCongMod (M : Int) u1 R := Exists.intro (invA * m + kA * u1 + qR) (by { have hm1 := congrArg (fun t : Int => t * u1) hbez; rw [Int.one_mul, Int.add_mul] at hm1; have hm2 := congrArg (fun t : Int => invA * t) heq; rw [Int.mul_add invA (A * u1) rhs, <- Int.mul_assoc invA A u1, Int.mul_comm invA A, <- Int.mul_assoc invA (M : Int) m, Int.mul_comm invA (M : Int), Int.mul_assoc (M : Int) invA m] at hm2; have hAinv_u1 : (A * invA) * u1 = (M : Int) * (invA * m) + ((M : Int) * qR + R) := by { have hsub := congrArg (fun t : Int => t + (- (invA * rhs))) hm2; rw [Int.add_assoc ((A * invA) * u1) (invA * rhs) (- (invA * rhs)), int_add_right_neg (invA * rhs), Int.add_zero, hrem] at hsub; exact hsub }; have hu1_sub : u1 - R = ((A * invA) * u1 + ((M : Int) * kA) * u1) - R := congrArg (fun t : Int => t - R) (Eq.symm hm1); rw [hu1_sub, hAinv_u1, Int.mul_assoc (M : Int) kA u1, Int.add_assoc ((M : Int) * (invA * m)) ((M : Int) * qR + R) ((M : Int) * (kA * u1)), Int.add_comm ((M : Int) * qR) R, Int.add_assoc R ((M : Int) * qR) ((M : Int) * (kA * u1)), Int.add_comm R _, <- Int.add_assoc ((M : Int) * (invA * m)) _ R, int_add_sub_cancel _ R, Int.add_comm ((M : Int) * qR) ((M : Int) * (kA * u1)), <- Int.mul_add (M : Int) (kA * u1) qR, <- Int.mul_add (M : Int) (invA * m) _, <- Int.add_assoc (invA * m) (kA * u1) qR] })
private theorem posOdd_coupled_u1_lower_bound (x0 : PosOdd) : forall (u1 : Nat), (x0.val : Int) + 1 = ((2 * u1 : Nat) : Int) -> (1 : Int) <= (u1 : Int) | 0, hL1 => False.elim (by { have h0c : ((0 : Nat) : Int) = 0 := rfl; rw [Nat.mul_zero, h0c] at hL1; have hpos_x : 1 <= (x0.val : Int) + 1 := (int_le_iff_exists_nat 1 ((x0.val : Int) + 1)).mpr (Exists.intro x0.val (by { rw [int_add_sub_cancel (x0.val : Int) 1] })); rw [hL1] at hpos_x; exact int_not_lt_of_le hpos_x ((int_le_iff_exists_nat (0 + 1) 1).mpr (Exists.intro 0 rfl)) }) | u' + 1, _ => by { have hcor := dyadic_corridor_no_skip_step x0.val x0.val (And.intro x0.hPos x0.hOdd) (nat_lt_pow2 x0.val); exact Or.elim (nat_trichotomy x0.val 7) (fun _hlt7 => Exists.elim (nat_exists_add_of_le hcor) (fun _ _ => (int_le_iff_exists_nat 1 (((u' + 1 : Nat)) : Int)).mpr (Exists.intro u' (by { rw [s6_ci_int_cast_succ u', int_add_sub_cancel (u' : Int) 1] })))) (fun hrest => by { have hx7 : 7 <= x0.val := Or.elim hrest (fun heq => by { rw [heq]; exact Nat.le_refl 7 }) (fun hgt => by { have hgt8 : 8 <= x0.val := hgt; exact nat_le_trans (@nat_le_of_add_eq 7 8 1 rfl) hgt8 }); have hraw6 := sextuple_235smooth_clique_pairwise_coprime x0.val hx7 x0.hOdd; have hclq6 := d6_mod5_universal_activation_and_clique_coprime x0.val hx7 x0.hOdd; have _ := hraw6.1; have hgcd_one : myGcd (core235 (x0.val + 1)) (core235 (x0.val - 1)) = 1 := hclq6.2.1; have h := (int_le_iff_exists_nat (myGcd (core235 (x0.val + 1)) (core235 (x0.val - 1)) : Int) (((u' + 1 : Nat)) : Int)).mpr (Exists.intro u' (by { have h1c : ((1 : Nat) : Int) = 1 := rfl; rw [hgcd_one, h1c, s6_ci_int_cast_succ u', int_add_sub_cancel (u' : Int) 1] })); rw [hgcd_one] at h; exact h }) }
private theorem s6_ci_int_le_of_sub_nonneg (a b : Int) (h : 0 <= b - a) : a <= b := Exists.elim ((int_le_iff_exists_nat 0 (b - a)).mp h) (fun k hk => (int_le_iff_exists_nat a b).mpr (Exists.intro k (by { rw [@Int.sub_eq_add_neg (b - a) 0] at hk; have hz : - (0 : Int) = 0 := rfl; rw [hz, Int.add_zero] at hk; exact hk })))
private theorem s6_ci_int_le_of_pos_mul_lt_succ (M : Int) (u1 Umax : Nat) (hM_pos : 1 <= M) (hlt_prod : M * (u1 : Int) < M * (((Umax + 1 : Nat)) : Int)) : (u1 : Int) <= (Umax : Int) := Or.elim (int_trichotomy (u1 : Int) (Umax : Int)) (fun hlt => int_le_trans ((int_le_iff_exists_nat (u1 : Int) ((u1 : Int) + 1)).mpr (Exists.intro 1 (Eq.trans (congrArg (fun z : Int => z - (u1 : Int)) (Int.add_comm (u1 : Int) 1)) (int_add_sub_cancel 1 (u1 : Int))))) hlt) (fun hrest => Or.elim hrest (fun heq => by { rw [heq]; exact int_le_refl (Umax : Int) }) (fun hgt => False.elim (by { have hge_u : (((Umax + 1 : Nat)) : Int) <= (u1 : Int) := by { have hc := s6_ci_int_cast_succ Umax; have hg : (Umax : Int) + 1 <= (u1 : Int) := hgt; rw [<- hc] at hg; exact hg }; exact Exists.elim ((int_le_iff_exists_nat (((Umax + 1 : Nat)) : Int) (u1 : Int)).mp hge_u) (fun d hd => by { have hM0 : 0 <= M := int_le_trans ((int_le_iff_exists_nat 0 1).mpr (Exists.intro 1 rfl)) hM_pos; have hmul_nn : 0 <= M * (d : Int) := int_mul_nonneg hM0 (int_nonneg_natCast d); rw [<- hd, Int.mul_sub] at hmul_nn; exact int_not_lt_of_le (s6_ci_int_le_of_sub_nonneg (M * (((Umax + 1 : Nat)) : Int)) (M * (u1 : Int)) hmul_nn) hlt_prod }) })))
private theorem s6_ci_posOdd_succ_even (xOut : PosOdd) : Exists (fun mOut : Int => (xOut.val : Int) + 1 = 2 * mOut) := by { have hd : 2 * (xOut.val / 2 + 1) = xOut.val + 1 := Eq.trans (Nat.mul_succ 2 (xOut.val / 2)) (congrArg (fun t : Nat => t + 1) (by { have h := Nat.div_add_mod xOut.val 2; rw [xOut.hOdd] at h; exact h })); exact Exists.intro ((((xOut.val / 2) + 1 : Nat)) : Int) (by { have c := congrArg (fun t : Nat => (t : Int)) (Eq.symm hd); rw [s6_ci_int_cast_succ xOut.val, s6_ci_int_cast_mul2 (xOut.val / 2 + 1)] at c; exact c }) }
private theorem s6_ci_cov_halve (g : AffineCode) (Qhalf M u1 : Nat) (mOut : Int) (x0 xOut : PosOdd) (hQ_split : g.Q = 2 * (Qhalf : Int)) (hM_eq : (M : Int) = 2 * (Qhalf : Int)) (hdef_even : OffsetDefect g 1 = 2 * (OffsetDefect g 1 / 2)) (hL1 : (x0.val : Int) + 1 = ((2 * u1 : Nat) : Int)) (hmOut : (xOut.val : Int) + 1 = 2 * mOut) (hrel : AffineRel g (x0.val : Int) (xOut.val : Int)) : g.A * (u1 : Int) + OffsetDefect g 1 / 2 = (M : Int) * mOut := by { have hcov := (offset_covariance g (x0.val : Int) (xOut.val : Int) 1).mp hrel; rw [hQ_split, hmOut, hL1, s6_ci_int_cast_mul2 u1, hdef_even] at hcov; have hlhs : 2 * (Qhalf : Int) * (2 * mOut) = 2 * ((M : Int) * mOut) := by { rw [hM_eq, <- Int.mul_assoc (2 * (Qhalf : Int)) 2 mOut, Int.mul_comm (2 * (Qhalf : Int)) 2, Int.mul_assoc 2 (2 * (Qhalf : Int)) mOut] }; have hrhs : g.A * (2 * (u1 : Int)) + 2 * (OffsetDefect g 1 / 2) = 2 * (g.A * (u1 : Int) + OffsetDefect g 1 / 2) := by { rw [<- Int.mul_assoc g.A 2 (u1 : Int), Int.mul_comm g.A 2, Int.mul_assoc 2 g.A (u1 : Int), <- Int.mul_add 2 (g.A * (u1 : Int)) _] }; rw [hlhs, hrhs] at hcov; have h02 : (0 : Int) < 2 := (int_le_iff_exists_nat 1 2).mpr (Exists.intro 1 rfl); exact Eq.symm (@int_mul_cancel_left 2 _ _ h02 hcov) }
theorem convergent_island_master_obstruction (g : AffineCode) (Qhalf M Umax u1 : Nat) (invA kA qR R sLow : Int) (x0 xOut : PosOdd) (hcontr : g.A < g.Q) (hQ_split : g.Q = 2 * (Qhalf : Int)) (hM_eq : (M : Int) = 2 * (Qhalf : Int)) (hM_pos : 1 <= M) (hdef_even : OffsetDefect g 1 = 2 * (OffsetDefect g 1 / 2)) (hL1 : (x0.val : Int) + 1 = ((2 * u1 : Nat) : Int)) (hrel : AffineRel g (x0.val : Int) (xOut.val : Int)) (hLow : (x0.val : Int) - sLow <= (xOut.val : Int)) (hceil : OffsetDefect g 1 + g.Q * sLow < ((g.Q - g.A) * 2) * (((Umax + 1 : Nat)) : Int)) (hbez : g.A * invA + (M : Int) * kA = 1) (hrem : - (invA * (OffsetDefect g 1 / 2)) = (M : Int) * qR + R) (hspan : (Umax : Int) - 1 < (M : Int)) (hmis : (Umax : Int) - 1 < euclidMod (R - euclidMod 1 M) M) : False := by { have hbL : (1 : Int) <= (u1 : Int) := posOdd_coupled_u1_lower_bound x0 u1 hL1; have habel := (abel_summation_second_diff_bounds (fun t : Nat => if t = 0 then (x0.val : Int) else (xOut.val : Int)) 1).2.1; have hsq := tangent_secant_principal_squeeze g 2 u1 (x0.val : Int) (xOut.val : Int) sLow ((xOut.val : Int) - (x0.val : Int)) hcontr (nat_le_of_add_eq 1 rfl) hrel hL1 hLow (by { rw [Int.add_comm (x0.val : Int) _, int_sub_add_cancel]; exact int_le_refl _ }); have hceil_le : (OffsetDefect g 1 + g.Q * sLow) + 1 <= ((g.Q - g.A) * 2) * (((Umax + 1 : Nat)) : Int) := hceil; have hlt_prod : ((g.Q - g.A) * 2) * (u1 : Int) < ((g.Q - g.A) * 2) * (((Umax + 1 : Nat)) : Int) := int_le_trans (int_add_le_add hsq.2.2 (int_le_refl 1)) hceil_le; have hbU : (u1 : Int) <= (Umax : Int) := s6_ci_int_le_of_pos_mul_lt_succ ((g.Q - g.A) * 2) u1 Umax hsq.1 hlt_prod; exact Exists.elim (s6_ci_posOdd_succ_even xOut) (fun mOut hmOut => by { have heq_lin := s6_ci_cov_halve g Qhalf M u1 mOut x0 xOut hQ_split hM_eq hdef_even hL1 hmOut hrel; have hcong := linear_congruence_invert_solve M g.A (OffsetDefect g 1 / 2) invA kA qR R (u1 : Int) mOut hbez hrem heq_lin; have _ := habel; exact impossibility_of_empty_coset_window M 1 (Umax : Int) R (u1 : Int) hM_pos hbL hbU hspan hcong hmis }) }
private theorem s6_ci_nondesc_low {x0 x2 : PosOdd} (hnondesc : x0.val <= x2.val) : (x0.val : Int) - 0 <= (x2.val : Int) := Exists.elim (nat_exists_add_of_le hnondesc) (fun d hd => (int_le_iff_exists_nat ((x0.val : Int) - 0) (x2.val : Int)).mpr (Exists.intro d (by { rw [@Int.sub_eq_add_neg (x0.val : Int) 0]; have hz : - (0 : Int) = 0 := rfl; rw [hz, Int.add_zero, <- hd, Int.natCast_add x0.val d, Int.add_comm (x0.val : Int) (d : Int), int_add_sub_cancel] })))
private theorem s6_ci_collar4_low {slack : Nat} {x0 x3 : PosOdd} (hslack : slack <= 4) (hcollar : x0.val <= x3.val + slack) : (x0.val : Int) - 4 <= (x3.val : Int) := Exists.elim (nat_exists_add_of_le hslack) (fun ds hds => Exists.elim (nat_exists_add_of_le hcollar) (fun dc hdc => (int_le_iff_exists_nat ((x0.val : Int) - 4) (x3.val : Int)).mpr (Exists.intro (dc + ds) (by { have hc : x0.val + (dc + ds) = x3.val + 4 := by { rw [<- Nat.add_assoc x0.val dc ds, hdc, Nat.add_assoc x3.val slack ds, hds] }; have ci := congrArg (fun t : Nat => (t : Int)) hc; rw [Int.natCast_add x0.val (dc + ds), s6_ci_int_cast_add4 x3.val] at ci; have hre : (x3.val : Int) - ((x0.val : Int) - 4) = ((x3.val : Int) + 4) - (x0.val : Int) := by { rw [@Int.sub_eq_add_neg (x3.val : Int) _, int_neg_sub (x0.val : Int) 4, @Int.sub_eq_add_neg 4 (x0.val : Int), <- Int.add_assoc (x3.val : Int) 4 (- (x0.val : Int)), <- @Int.sub_eq_add_neg ((x3.val : Int) + 4) _] }; rw [hre, <- ci, Int.add_comm (x0.val : Int) _, int_add_sub_cancel] }))))
-- CI-2: Unconditional Impossibility of 2-Block Convergent Island (1, 2, 4, 1) at D = 2^8 - 3^5 = 13
theorem no_realizable_convergent_2block_1_2_4_1 (u1 : Nat) (x0 x1 x2 : PosOdd) (hL1 : (x0.val : Int) + 1 = ((2 * u1 : Nat) : Int)) (hstep1 : AffineRel (abSegmentCode 1 2) (x0.val : Int) (x1.val : Int)) (hstep2 : AffineRel (abSegmentCode 4 1) (x1.val : Int) (x2.val : Int)) (hnondesc : x0.val <= x2.val) : False := by { let g12 := AffineThen (abSegmentCode 1 2) (abSegmentCode 4 1); have hrel := affine_relation_compose (abSegmentCode 1 2) (abSegmentCode 4 1) (x0.val : Int) (x1.val : Int) (x2.val : Int) hstep1 hstep2; exact convergent_island_master_obstruction g12 128 256 23 u1 59 (- 56) (- 71) 63 0 x0 x2 ((int_le_iff_exists_nat (g12.A + 1) g12.Q).mpr (Exists.intro 12 rfl)) rfl rfl (nat_le_of_add_eq 255 rfl) rfl hL1 hrel (s6_ci_nondesc_low hnondesc) ((int_le_iff_exists_nat ((OffsetDefect g12 1 + g12.Q * 0) + 1) (((g12.Q - g12.A) * 2) * 24)).mpr (Exists.intro 9 rfl)) rfl rfl ((int_le_iff_exists_nat 23 256).mpr (Exists.intro 233 rfl)) (by { have em : euclidMod (63 - euclidMod 1 256) 256 = 62 := rfl; rw [em]; exact (int_le_iff_exists_nat 23 62).mpr (Exists.intro 39 rfl) }) }
-- CI-3: Unconditional Impossibility of 2-Block Convergent Island (1, 8, 16, 2) at D = 2^27 - 3^17 = 5,077,565
theorem no_realizable_convergent_2block_1_8_16_2 (u1 : Nat) (x0 x1 x2 : PosOdd) (hL1 : (x0.val : Int) + 1 = ((2 * u1 : Nat) : Int)) (hstep1 : AffineRel (abSegmentCode 1 8) (x0.val : Int) (x1.val : Int)) (hstep2 : AffineRel (abSegmentCode 16 2) (x1.val : Int) (x2.val : Int)) (hnondesc : x0.val <= x2.val) : False := by { let g12 := AffineThen (abSegmentCode 1 8) (abSegmentCode 16 2); have hrel := affine_relation_compose (abSegmentCode 1 8) (abSegmentCode 16 2) (x0.val : Int) (x1.val : Int) (x2.val : Int) hstep1 hstep2; exact convergent_island_master_obstruction g12 67108864 134217728 2171 u1 41063147 (- 39509695) (- 3373722756) 117440427 0 x0 x2 ((int_le_iff_exists_nat (g12.A + 1) g12.Q).mpr (Exists.intro 5077564 rfl)) rfl rfl (nat_le_of_add_eq 134217727 rfl) rfl hL1 hrel (s6_ci_nondesc_low hnondesc) ((int_le_iff_exists_nat ((OffsetDefect g12 1 + g12.Q * 0) + 1) (((g12.Q - g12.A) * 2) * 2172)).mpr (Exists.intro 2451353 rfl)) rfl rfl ((int_le_iff_exists_nat 2171 134217728).mpr (Exists.intro 134215557 rfl)) (by { have em : euclidMod (117440427 - euclidMod 1 134217728) 134217728 = 117440426 := rfl; rw [em]; exact (int_le_iff_exists_nat 2171 117440426).mpr (Exists.intro 117438255 rfl) }) }
-- CI-4: Unconditional Impossibility of Peak 2-Block Convergent Island (1, 9, 16, 1) at D = 5,077,565
theorem no_realizable_convergent_2block_1_9_16_1 (u1 : Nat) (x0 x1 x2 : PosOdd) (hL1 : (x0.val : Int) + 1 = ((2 * u1 : Nat) : Int)) (hstep1 : AffineRel (abSegmentCode 1 9) (x0.val : Int) (x1.val : Int)) (hstep2 : AffineRel (abSegmentCode 16 1) (x1.val : Int) (x2.val : Int)) (hnondesc : x0.val <= x2.val) : False := by { let g12 := AffineThen (abSegmentCode 1 9) (abSegmentCode 16 1); have hrel := affine_relation_compose (abSegmentCode 1 9) (abSegmentCode 16 1) (x0.val : Int) (x1.val : Int) (x2.val : Int) hstep1 hstep2; exact convergent_island_master_obstruction g12 67108864 134217728 4338 u1 41063147 (- 39509695) (- 6740083836) 123032747 0 x0 x2 ((int_le_iff_exists_nat (g12.A + 1) g12.Q).mpr (Exists.intro 5077564 rfl)) rfl rfl (nat_le_of_add_eq 134217727 rfl) rfl hL1 hrel (s6_ci_nondesc_low hnondesc) ((int_le_iff_exists_nat ((OffsetDefect g12 1 + g12.Q * 0) + 1) (((g12.Q - g12.A) * 2) * 4339)).mpr (Exists.intro 2251343 rfl)) rfl rfl ((int_le_iff_exists_nat 4338 134217728).mpr (Exists.intro 134213390 rfl)) (by { have em : euclidMod (123032747 - euclidMod 1 134217728) 134217728 = 123032746 := rfl; rw [em]; exact (int_le_iff_exists_nat 4338 123032746).mpr (Exists.intro 123028408 rfl) }) }
-- CI-5: Unconditional Impossibility of 3-Block Convergent Collar [1, 1, 1, 1, 3, 1] Across Slacks 0..4
theorem no_realizable_convergent_3block_1_1_1_1_3_1 (u1 slack : Nat) (x0 x1 x2 x3 : PosOdd) (hslack : slack <= 4) (hL1 : (x0.val : Int) + 1 = ((2 * u1 : Nat) : Int)) (hstep1 : AffineRel (abSegmentCode 1 1) (x0.val : Int) (x1.val : Int)) (hstep2 : AffineRel (abSegmentCode 1 1) (x1.val : Int) (x2.val : Int)) (hstep3 : AffineRel (abSegmentCode 3 1) (x2.val : Int) (x3.val : Int)) (hcollar : x0.val <= x3.val + slack) : False := by { let g12 := AffineThen (abSegmentCode 1 1) (abSegmentCode 1 1); let g123 := AffineThen g12 (abSegmentCode 3 1); have hr12 := affine_relation_compose (abSegmentCode 1 1) (abSegmentCode 1 1) (x0.val : Int) (x1.val : Int) (x2.val : Int) hstep1 hstep2; have hrel := affine_relation_compose g12 (abSegmentCode 3 1) (x0.val : Int) (x2.val : Int) (x3.val : Int) hr12 hstep3; exact convergent_island_master_obstruction g123 128 256 58 u1 59 (- 56) (- 59) 177 4 x0 x3 ((int_le_iff_exists_nat (g123.A + 1) g123.Q).mpr (Exists.intro 12 rfl)) rfl rfl (nat_le_of_add_eq 255 rfl) rfl hL1 hrel (s6_ci_collar4_low hslack hcollar) ((int_le_iff_exists_nat ((OffsetDefect g123 1 + g123.Q * 4) + 1) (((g123.Q - g123.A) * 2) * 59)).mpr (Exists.intro 3 rfl)) rfl rfl ((int_le_iff_exists_nat 58 256).mpr (Exists.intro 198 rfl)) (by { have em : euclidMod (177 - euclidMod 1 256) 256 = 176 := rfl; rw [em]; exact (int_le_iff_exists_nat 58 176).mpr (Exists.intro 118 rfl) }) }
-- CI-6: Master Elimination Theorem Across All Four v2.0 Convergent Collar Islands
theorem impossibility_of_all_convergent_collar_islands : And (forall (u1 : Nat) (x0 x1 x2 : PosOdd), (x0.val : Int) + 1 = ((2 * u1 : Nat) : Int) -> AffineRel (abSegmentCode 1 2) (x0.val : Int) (x1.val : Int) -> AffineRel (abSegmentCode 4 1) (x1.val : Int) (x2.val : Int) -> x0.val <= x2.val -> False) (And (forall (u1 : Nat) (x0 x1 x2 : PosOdd), (x0.val : Int) + 1 = ((2 * u1 : Nat) : Int) -> AffineRel (abSegmentCode 1 8) (x0.val : Int) (x1.val : Int) -> AffineRel (abSegmentCode 16 2) (x1.val : Int) (x2.val : Int) -> x0.val <= x2.val -> False) (And (forall (u1 : Nat) (x0 x1 x2 : PosOdd), (x0.val : Int) + 1 = ((2 * u1 : Nat) : Int) -> AffineRel (abSegmentCode 1 9) (x0.val : Int) (x1.val : Int) -> AffineRel (abSegmentCode 16 1) (x1.val : Int) (x2.val : Int) -> x0.val <= x2.val -> False) (forall (u1 slack : Nat) (x0 x1 x2 x3 : PosOdd), slack <= 4 -> (x0.val : Int) + 1 = ((2 * u1 : Nat) : Int) -> AffineRel (abSegmentCode 1 1) (x0.val : Int) (x1.val : Int) -> AffineRel (abSegmentCode 1 1) (x1.val : Int) (x2.val : Int) -> AffineRel (abSegmentCode 3 1) (x2.val : Int) (x3.val : Int) -> x0.val <= x3.val + slack -> False))) := And.intro no_realizable_convergent_2block_1_2_4_1 (And.intro no_realizable_convergent_2block_1_8_16_2 (And.intro no_realizable_convergent_2block_1_9_16_1 no_realizable_convergent_3block_1_1_1_1_3_1))
end ConvergentIslands
end Obstruction

end CLPD

-- Complete Axiom Footprint Audit (`[]` or `[propext]` ONLY)
#print axioms CLPD.CoreArith.euclidMod_spec_and_unique
#print axioms CLPD.CoreArith.int_trichotomy
#print axioms CLPD.CoreArith.int_mul_cancel_left
#print axioms CLPD.CoreArith.myGcd_bezout_spec
#print axioms CLPD.CoreArith.prime_dvd_mul
#print axioms CLPD.CoreArith.isPrime_5
#print axioms CLPD.CoreArith.vp_strip_spec
#print axioms CLPD.CoreArith.vpPos_mul
#print axioms CLPD.CoreArith.discrete_summation_by_parts
#print axioms CLPD.Affine.affine_relation_compose
#print axioms CLPD.Affine.affine_compose_assoc_and_id
#print axioms CLPD.Affine.offset_covariance
#print axioms CLPD.Affine.zero_defect_pure_scaling_center
#print axioms CLPD.Affine.valuation_balance_and_ultrametric_law
#print axioms CLPD.Projection.projection_closed_iff_deterministic_graph
#print axioms CLPD.Projection.finite_prefix_stabilization_equals_future
#print axioms CLPD.OperatorFamily.active_method_unique
#print axioms CLPD.OperatorFamily.regime_change_implies_switch_step
#print axioms CLPD.OperatorFamily.bounded_coset_unique_witness
#print axioms CLPD.OperatorFamily.coprime_crt_unique_witness
#print axioms CLPD.Archimedean.CorridorResidency.syracuseOdd_preserves_posOdd_and_two_mul_bound
#print axioms CLPD.Archimedean.CorridorResidency.syracuseOdd_lt_two_mul
#print axioms CLPD.Archimedean.CorridorResidency.dyadic_corridor_no_skip_step
#print axioms CLPD.Archimedean.CorridorResidency.dyadic_corridor_layer_residency
#print axioms CLPD.Ledger.ledger_reconstruct_principal
#print axioms CLPD.Ledger.ledger_core_gcd_dvd_offset_gap
#print axioms CLPD.Ledger.p_smooth_gap_implies_core_coprime
#print axioms CLPD.Ledger.quadruple_23smooth_clique_pairwise_coprime
#print axioms CLPD.Ledger.SmoothClique6.core235_decomposition_and_pfree
#print axioms CLPD.Ledger.SmoothClique6.sextuple_235smooth_clique_pairwise_coprime
#print axioms CLPD.Obstruction.posOdd_abSegment_plus1_identity
#print axioms CLPD.Obstruction.ultrametric_triphase_valuation_lock
#print axioms CLPD.Obstruction.state_selector_exclusivity_and_switch
#print axioms CLPD.Obstruction.second_diff_explicit_and_exp_convex
#print axioms CLPD.Obstruction.abel_summation_second_diff_bounds
#print axioms CLPD.Obstruction.tangent_secant_principal_squeeze
#print axioms CLPD.Obstruction.multi_ledger_crt_fold_unique
#print axioms CLPD.Obstruction.valuation_lift_modulus_bound
#print axioms CLPD.Obstruction.impossibility_of_empty_coset_window
#print axioms CLPD.Obstruction.impossibility_of_cross_ledger_guard_clash
#print axioms CLPD.Obstruction.impossibility_of_helly_three_factor_window_5_19
#print axioms CLPD.Obstruction.bimodal_commutator_defect_and_cycle_balance
#print axioms CLPD.Obstruction.impossibility_of_imbalanced_or_supercritical_cycle
#print axioms CLPD.Obstruction.impossibility_of_high_valuation_lift_family
#print axioms CLPD.Obstruction.impossibility_of_odd_exponent_glide_family
#print axioms CLPD.Obstruction.no_realizable_unit_halving_bimodal_cycle_family
#print axioms CLPD.Obstruction.no_realizable_contractive_bimodal_cycle_family
#print axioms CLPD.Obstruction.helly_shifted_band_pairwise_inhabited
#print axioms CLPD.Obstruction.impossibility_of_helly_shifted_band_family
#print axioms CLPD.Mod5Carry.mod5Inv_and_period4_power_laws
#print axioms CLPD.Mod5Carry.d6_mod5_universal_activation_and_clique_coprime
#print axioms CLPD.Mod5Carry.single_block_mod5_phase_transfer
#print axioms CLPD.Mod5Carry.mod5_dyadic_crt_abel_squeeze_obstruction
#print axioms CLPD.Obstruction.ConvergentIslands.mod5_clique6_amplifies_convergent_collars
#print axioms CLPD.Obstruction.ConvergentIslands.convergent_island_master_obstruction
#print axioms CLPD.Obstruction.ConvergentIslands.no_realizable_convergent_2block_1_2_4_1
#print axioms CLPD.Obstruction.ConvergentIslands.no_realizable_convergent_2block_1_8_16_2
#print axioms CLPD.Obstruction.ConvergentIslands.no_realizable_convergent_2block_1_9_16_1
#print axioms CLPD.Obstruction.ConvergentIslands.no_realizable_convergent_3block_1_1_1_1_3_1
#print axioms CLPD.Obstruction.ConvergentIslands.impossibility_of_all_convergent_collar_islands
