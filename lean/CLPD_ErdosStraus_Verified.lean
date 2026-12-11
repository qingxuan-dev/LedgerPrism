-- =============================================================================
-- CLPD x Erdos-Straus Conjecture (4/n = 1/x + 1/y + 1/z)
-- Multi-Offset Divisor Ledger, Mod-840 Dichotomy, Unconditional n <= 10368
-- Closure & Fermat/Sophie-Germain Quadratic-Residue Covering Obstruction
--
-- Environment : Pure Lean 4 Core (Lean v4.37.0-rc2, Init only, 0 imports)
-- Axiom Audit : 0 custom axioms, 0 sorry, 0 omega, 0 decide, 0 Classical.choice,
--               0 Quot.sound -- Every public theorem uses [] or [propext] ONLY.
-- =============================================================================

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

-- BEGIN E1 BODY
namespace ErdosStraus

open CLPD.CoreArith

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

-- ESC-0: Constructive Prime Factor Extraction for Every Integer n >= 2
theorem exists_prime_divisor_of_ge2 (n : Nat) (hn : 2 <= n) :
    Exists (fun p : Nat => And (IsPrimeNat p) (NatDvd p n)) :=
  exists_prime_factor_fuel n n hn (Nat.le_refl n)

def ESCWitness (n x y z : Nat) : Prop :=
  And (1 <= x) (And (1 <= y) (And (1 <= z) (4 * x * y * z = n * (x * y + x * z + y * z))))

def ErdosStrausHolds (n : Nat) : Prop :=
  Exists (fun x : Nat => Exists (fun y : Nat => Exists (fun z : Nat => ESCWitness n x y z)))

private theorem e1_mul_pos {a b : Nat} (ha : 1 <= a) (hb : 1 <= b) : 1 <= a * b := by {
  have m := Nat.mul_le_mul ha hb; rw [Nat.one_mul] at m; exact m }

private theorem e1_mul4 (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by {
  rw [Nat.mul_assoc a b (c * d), <- Nat.mul_assoc b c d, Nat.mul_comm b c,
      Nat.mul_assoc c b d, <- Nat.mul_assoc a c (b * d)] }

private theorem e1_scale_pair (k a b : Nat) : (k * k) * (a * b) = (k * a) * (k * b) :=
  e1_mul4 k k a b

private theorem e1_scale_lhs (k x y z : Nat) :
    4 * (k * x) * (k * y) * (k * z) = (k * k * k) * (4 * x * y * z) := by {
  have h1 : 4 * (k * x) = k * (4 * x) := by {
    rw [<- Nat.mul_assoc 4 k x, Nat.mul_comm 4 k, Nat.mul_assoc k 4 x] };
  exact Eq.trans (congrArg (fun t : Nat => t * (k * y) * (k * z)) h1)
    (Eq.trans (congrArg (fun t : Nat => t * (k * z)) (e1_mul4 k (4 * x) k y))
      (e1_mul4 (k * k) (4 * x * y) k z)) }

private theorem e1_scale_rhs (m k x y z : Nat) :
    (m * k) * ((k * x) * (k * y) + (k * x) * (k * z) + (k * y) * (k * z)) =
    (k * k * k) * (m * (x * y + x * z + y * z)) := by {
  rw [<- e1_scale_pair k x y, <- e1_scale_pair k x z, <- e1_scale_pair k y z,
      <- Nat.mul_add (k * k) (x * y) (x * z), <- Nat.mul_add (k * k) _ (y * z),
      <- Nat.mul_assoc (m * k) (k * k) _,
      Nat.mul_assoc m k (k * k), <- Nat.mul_assoc k k k,
      Nat.mul_comm m (k * k * k), Nat.mul_assoc (k * k * k) m _] }

-- ESC-1: Multiplicative Scaling Invariance
theorem esc_mul_scale (m k : Nat) (hk : 1 <= k) (hm : ErdosStrausHolds m) :
    ErdosStrausHolds (m * k) :=
  Exists.elim hm (fun x hx => Exists.elim hx (fun y hy => Exists.elim hy (fun z hz =>
    Exists.intro (k * x) (Exists.intro (k * y) (Exists.intro (k * z) (And.intro
      (e1_mul_pos hk hz.1)
      (And.intro (e1_mul_pos hk hz.2.1)
        (And.intro (e1_mul_pos hk hz.2.2.1) (by {
          rw [e1_scale_lhs k x y z, e1_scale_rhs m k x y z, hz.2.2.2] })))))))))

-- ESC-2: Explicit Base Prime Witnesses for p in {2, 3, 5, 7}
theorem esc_base_primes_2_3_5_7 :
    And (ErdosStrausHolds 2)
      (And (ErdosStrausHolds 3)
        (And (ErdosStrausHolds 5) (ErdosStrausHolds 7))) :=
  And.intro
    (Exists.intro 1 (Exists.intro 2 (Exists.intro 2 (And.intro (Nat.le_refl 1) (And.intro (nat_le_of_add_eq 1 rfl) (And.intro (nat_le_of_add_eq 1 rfl) rfl))))))
    (And.intro
      (Exists.intro 1 (Exists.intro 4 (Exists.intro 12 (And.intro (Nat.le_refl 1) (And.intro (nat_le_of_add_eq 3 rfl) (And.intro (nat_le_of_add_eq 11 rfl) rfl))))))
      (And.intro
        (Exists.intro 2 (Exists.intro 4 (Exists.intro 20 (And.intro (nat_le_of_add_eq 1 rfl) (And.intro (nat_le_of_add_eq 3 rfl) (And.intro (nat_le_of_add_eq 19 rfl) rfl))))))
        (Exists.intro 2 (Exists.intro 15 (Exists.intro 210 (And.intro (nat_le_of_add_eq 1 rfl) (And.intro (nat_le_of_add_eq 14 rfl) (And.intro (nat_le_of_add_eq 209 rfl) rfl))))))))

private theorem e1_ndvd_2_of_ge3 {p : Nat} (hp3 : 3 <= p) (hd2 : NatDvd p 2) : False :=
  Exists.elim hd2 (fun k hk => by {
    cases k with
    | zero => rw [Nat.mul_zero] at hk; cases hk
    | succ k' =>
      have m := Nat.mul_le_mul hp3 (nat_le_of_add_eq k' (Nat.add_comm 1 k') : 1 <= k' + 1);
      rw [Nat.mul_one, <- hk] at m; exact nat_not_lt_of_le m (Nat.le_refl 3) })

-- ESC-3: Odd Prime Denominator Divisibility Dichotomy (1 or 2 Denominators Divisible by p)
theorem esc_odd_prime_denominator_divisibility
    (p x y z : Nat) (hp : IsPrimeNat p) (hp3 : 3 <= p) (hw : ESCWitness p x y z) :
    And (Or (NatDvd p x) (Or (NatDvd p y) (NatDvd p z)))
        (Not (And (NatDvd p x) (And (NatDvd p y) (NatDvd p z)))) := by {
  have hd4xyz : NatDvd p (4 * x * y * z) := Exists.intro (x * y + x * z + y * z) hw.2.2.2;
  have hnd4 : Not (NatDvd p 4) := fun hd4 =>
    Or.elim (prime_dvd_mul hp (by { have e : 2 * 2 = 4 := rfl; rw [e]; exact hd4 }))
      (fun hd2 => e1_ndvd_2_of_ge3 hp3 hd2) (fun hd2 => e1_ndvd_2_of_ge3 hp3 hd2);
  have hatleast1 : Or (NatDvd p x) (Or (NatDvd p y) (NatDvd p z)) :=
    Or.elim (prime_dvd_mul hp hd4xyz)
      (fun hd4xy => Or.elim (prime_dvd_mul hp hd4xy)
        (fun hd4x => Or.elim (prime_dvd_mul hp hd4x)
          (fun hd4 => False.elim (hnd4 hd4))
          (fun hdx => Or.inl hdx))
        (fun hdy => Or.inr (Or.inl hdy)))
      (fun hdz => Or.inr (Or.inr hdz));
  have hnotall3 : Not (And (NatDvd p x) (And (NatDvd p y) (NatDvd p z))) := fun hall =>
    Exists.elim hall.1 (fun a ha => Exists.elim hall.2.1 (fun b hb => Exists.elim hall.2.2 (fun c hc => by {
      have ha1 : 1 <= a := by { cases a with | zero => rw [Nat.mul_zero] at ha; have hx := hw.1; rw [ha] at hx; cases hx | succ a' => exact nat_le_of_add_eq a' (Nat.add_comm 1 a') };
      have hb1 : 1 <= b := by { cases b with | zero => rw [Nat.mul_zero] at hb; have hy := hw.2.1; rw [hb] at hy; cases hy | succ b' => exact nat_le_of_add_eq b' (Nat.add_comm 1 b') };
      have hc1 : 1 <= c := by { cases c with | zero => rw [Nat.mul_zero] at hc; have hz := hw.2.2.1; rw [hc] at hz; cases hz | succ c' => exact nat_le_of_add_eq c' (Nat.add_comm 1 c') };
      have hp1 : 1 <= p := nat_le_trans (nat_le_of_add_eq 2 rfl) hp3;
      have hxyz_pos : 1 <= a * b * c := e1_mul_pos (e1_mul_pos ha1 hb1) hc1;
      have hab_le : a * b <= a * b * c := by { have m := Nat.mul_le_mul_left (a * b) hc1; rw [Nat.mul_one] at m; exact m };
      have hac_le : a * c <= a * b * c := by {
        have m := Nat.mul_le_mul_left (a * c) hb1;
        rw [Nat.mul_one, Nat.mul_assoc a c b, Nat.mul_comm c b, <- Nat.mul_assoc a b c] at m; exact m };
      have hbc_le : b * c <= a * b * c := by {
        have m := Nat.mul_le_mul_right (b * c) ha1;
        rw [Nat.one_mul, <- Nat.mul_assoc a b c] at m; exact m };
      have hsum_le : a * b + a * c + b * c <= 3 * (a * b * c) := by {
        have s3 : 3 * (a * b * c) = (a * b * c + a * b * c) + a * b * c := by {
          have t : 3 = (1 + 1) + 1 := rfl; rw [t, Nat.add_mul, Nat.add_mul, Nat.one_mul] };
        rw [s3]; exact nat_add_le_add (nat_add_le_add hab_le hac_le) hbc_le };
      have hlt_4 : 3 * (a * b * c) < 4 * (a * b * c) := by {
        have s4 : 4 * (a * b * c) = 3 * (a * b * c) + a * b * c := by {
          have t : 4 = 3 + 1 := rfl; rw [t, Nat.add_mul, Nat.one_mul] };
        rw [s4]; exact nat_add_le_add (Nat.le_refl _) hxyz_pos };
      have hsum_lt : a * b + a * c + b * c < 4 * (a * b * c) := nat_le_trans (nat_add_le_add hsum_le (Nat.le_refl 1)) hlt_4;
      have hp3_pos : 1 <= p * p * p := e1_mul_pos (e1_mul_pos hp1 hp1) hp1;
      have hmul_lt : (p * p * p) * (a * b + a * c + b * c + 1) <= (p * p * p) * (4 * a * b * c) := by {
        have e4 : 4 * (a * b * c) = 4 * a * b * c :=
        Eq.trans (Eq.symm (Nat.mul_assoc 4 (a * b) c)) (congrArg (fun t : Nat => t * c) (Eq.symm (Nat.mul_assoc 4 a b)));
        rw [<- e4]; exact Nat.mul_le_mul_left (p * p * p) hsum_lt };
      rw [Nat.mul_add (p * p * p) _ 1, Nat.mul_one] at hmul_lt;
      have hl_eq : 4 * x * y * z = (p * p * p) * (4 * a * b * c) := by {
        rw [ha, hb, hc]; exact e1_scale_lhs p a b c };
      have hr_eq : p * (x * y + x * z + y * z) = (p * p * p) * (a * b + a * c + b * c) := by {
        rw [ha, hb, hc, <- e1_scale_pair p a b, <- e1_scale_pair p a c, <- e1_scale_pair p b c,
            <- Nat.mul_add (p * p) (a * b) (a * c), <- Nat.mul_add (p * p) _ (b * c),
            <- Nat.mul_assoc p (p * p) _, Nat.mul_assoc p p p] };
      rw [<- hl_eq, <- hr_eq, <- hw.2.2.2] at hmul_lt;
      have hbad : 4 * x * y * z + 1 <= 4 * x * y * z :=
        nat_le_trans (nat_add_le_add (Nat.le_refl _) hp3_pos) hmul_lt;
      exact nat_not_lt_of_le (Nat.le_refl _) hbad })));
  exact And.intro hatleast1 hnotall3 }

-- ESC-4a: Unconditional Strict Lower Bound n < 4 * x for Every Unit-Fraction Term
theorem esc_term_lower_bound (n x y z : Nat) (hn : 1 <= n) (hw : ESCWitness n x y z) :
    n < 4 * x :=
  Or.elim (nat_trichotomy n (4 * x)) (fun h => h) (fun hr =>
    False.elim (by {
      have hge : 4 * x <= n := Or.elim hr (fun he => by { rw [he]; exact Nat.le_refl _ }) (fun hg => nat_le_trans (nat_le_of_add_eq 1 rfl) hg);
      have hm : (4 * x) * (y * z) <= n * (y * z) := Nat.mul_le_mul_right (y * z) hge;
      rw [<- Nat.mul_assoc (4 * x) y z] at hm;
      have hxy_pos : 1 <= x * y := e1_mul_pos hw.1 hw.2.1;
      have hsum_gt : y * z + 1 <= x * y + x * z + y * z := by {
        have p2 : 1 <= x * y + x * z := nat_le_trans hxy_pos (nat_le_of_add_eq (x * z) rfl);
        rw [Nat.add_comm (x * y + x * z) (y * z)];
        exact nat_add_le_add (Nat.le_refl (y * z)) p2 };
      have hmul_gt : n * (y * z + 1) <= n * (x * y + x * z + y * z) := Nat.mul_le_mul_left n hsum_gt;
      rw [Nat.mul_add n (y * z) 1, Nat.mul_one, <- hw.2.2.2] at hmul_gt;
      have hbad : n * (y * z) + 1 <= n * (y * z) :=
        nat_le_trans (nat_add_le_add (Nat.le_refl _) hn) (nat_le_trans hmul_gt hm);
      exact nat_not_lt_of_le (Nat.le_refl _) hbad }))

-- ESC-4b: Archimedean Ordered Denominator Corridor (n < 4*x <= 3*n for x <= y <= z)
theorem esc_archimedean_corridor_window
    (n x y z : Nat) (hn : 1 <= n) (hxy : x <= y) (hyz : y <= z) (hw : ESCWitness n x y z) :
    And (n < 4 * x) (4 * x <= 3 * n) := by {
  have hyz_pos : 1 <= y * z := e1_mul_pos hw.2.1 hw.2.2.1;
  have hlt := esc_term_lower_bound n x y z hn hw;
  have hle : 4 * x <= 3 * n := Or.elim (nat_trichotomy (3 * n) (4 * x))
    (fun hgt => False.elim (by {
      have hxy_le : x * y <= y * z := nat_le_trans (Nat.mul_le_mul_right y hxy) (Nat.mul_le_mul_left y hyz);
      have hxz_le : x * z <= y * z := Nat.mul_le_mul_right z hxy;
      have hsum_le : x * y + x * z + y * z <= 3 * (y * z) := by {
        have s3 : 3 * (y * z) = (y * z + y * z) + y * z := by {
          have t : 3 = (1 + 1) + 1 := rfl; rw [t, Nat.add_mul, Nat.add_mul, Nat.one_mul] };
        rw [s3]; exact nat_add_le_add (nat_add_le_add hxy_le hxz_le) (Nat.le_refl _) };
      have hrhs_le : n * (x * y + x * z + y * z) <= (3 * n) * (y * z) := by {
        have m := Nat.mul_le_mul_left n hsum_le;
        rw [<- Nat.mul_assoc n 3 (y * z), Nat.mul_comm n 3] at m; exact m };
      have hlhs_ge : (3 * n + 1) * (y * z) <= (4 * x) * (y * z) := Nat.mul_le_mul_right (y * z) hgt;
      rw [Nat.add_mul (3 * n) 1 (y * z), Nat.one_mul, <- Nat.mul_assoc (4 * x) y z, hw.2.2.2] at hlhs_ge;
      have hbad : (3 * n) * (y * z) + 1 <= (3 * n) * (y * z) :=
        nat_le_trans (nat_add_le_add (Nat.le_refl _) hyz_pos) (nat_le_trans hlhs_ge hrhs_le);
      exact nat_not_lt_of_le (Nat.le_refl _) hbad }))
    (fun hr => Or.elim hr (fun he => by { rw [<- he]; exact Nat.le_refl _ }) (fun hlt3 => nat_le_trans (nat_le_of_add_eq 1 rfl) hlt3));
  exact And.intro hlt hle }

-- ESC-5: Complete Constructive Reduction from All Integers n >= 2 to Odd Primes p >= 3
theorem esc_reduces_to_odd_primes
    (hodd_primes : forall p : Nat, IsPrimeNat p -> 3 <= p -> ErdosStrausHolds p) :
    forall n : Nat, 2 <= n -> ErdosStrausHolds n :=
  fun n hn => Exists.elim (exists_prime_divisor_of_ge2 n hn) (fun p hp =>
    Exists.elim hp.2 (fun k hk => by {
      have hk1 : 1 <= k := by {
        cases k with
        | zero => rw [Nat.mul_zero] at hk; rw [hk] at hn; cases hn
        | succ k' => exact nat_le_of_add_eq k' (Nat.add_comm 1 k') };
      have hp_esc : ErdosStrausHolds p :=
        Or.elim (nat_trichotomy p 2)
          (fun hlt2 => False.elim (nat_not_lt_of_le hp.1.1 hlt2))
          (fun hr => Or.elim hr
            (fun heq2 => by { rw [heq2]; exact esc_base_primes_2_3_5_7.1 })
            (fun hgt2 => hodd_primes p hp.1 hgt2));
      rw [hk]; exact esc_mul_scale p k hk1 hp_esc }))

-- =============================================================================

-- STAGE 2: CLPD Offset-Divisor Equivalence & Master Type-I / Type-II Kernels

-- =============================================================================

-- BEGIN E2 BODY
private theorem e2_sub_mul (a b c : Int) : (a - b) * c = a * c - b * c := (by { rw [@Int.sub_eq_add_neg a b, Int.mul_comm (a + - b) c, Int.mul_add c a (- b), Int.mul_comm c a, Int.mul_comm c (- b), Int.neg_mul b c, <- @Int.sub_eq_add_neg (a * c) (b * c)] })
private theorem e2_mul_sub (a b c : Int) : a * (b - c) = a * b - a * c := (by { rw [@Int.sub_eq_add_neg b c, Int.mul_add a b (- c), Int.mul_neg a c, <- @Int.sub_eq_add_neg (a * b) (a * c)] })
private theorem e2_prod_sub (P Q N : Int) : (P - N) * (Q - N) = (P * Q - P * N) + - (N * Q) + N * N := (by {
rw [e2_sub_mul P N (Q - N), e2_mul_sub P Q N, e2_mul_sub N Q N, @Int.sub_eq_add_neg (P * Q - P * N) (N * Q - N * N), int_neg_sub (N * Q) (N * N), @Int.sub_eq_add_neg (N * N) (N * Q), Int.add_comm (N * N) (- (N * Q)), <- Int.add_assoc (P * Q - P * N) (- (N * Q)) (N * N)] })
theorem two_unit_fraction_divisor_identity (d N y z : Int) (hd : 0 < d) :
    (d * y * z = N * (y + z)) <-> ((d * y - N) * (d * z - N) = N * N) := (by {
have hexp : (d * y - N) * (d * z - N) = d * (d * y * z - N * (y + z)) + N * N := by {
rw [e2_prod_sub (d * y) (d * z) N, e2_mul_sub d (d * y * z) (N * (y + z)), Int.mul_add N y z, Int.mul_add d (N * y) (N * z)];
have r1 : d * y * (d * z) = d * (d * y * z) := by { rw [<- Int.mul_assoc (d * y) d z, Int.mul_comm (d * y) d, Int.mul_assoc d (d * y) z] };
have r2 : d * y * N = d * (N * y) := by { rw [Int.mul_assoc d y N, Int.mul_comm y N] };
have r3 : N * (d * z) = d * (N * z) := by { rw [<- Int.mul_assoc N d z, Int.mul_comm N d, Int.mul_assoc d N z] };
rw [r1, r2, r3, @Int.sub_eq_add_neg (d * (d * y * z)) (d * (N * y)), @Int.sub_eq_add_neg (d * (d * y * z)) (d * (N * y) + d * (N * z)), int_neg_add (d * (N * y)) (d * (N * z)), Int.add_assoc (d * (d * y * z)) (- (d * (N * y))) (- (d * (N * z)))] };
exact Iff.intro (fun heq => by { rw [hexp, heq, int_sub_self, Int.mul_zero, Int.zero_add] }) (fun hp => by {
rw [hexp] at hp; have hs := congrArg (fun t : Int => t - N * N) hp; rw [int_add_sub_cancel, int_sub_self] at hs;
have hm : d * (d * y * z - N * (y + z)) = d * 0 := by { rw [Int.mul_zero]; exact hs }; exact int_eq_of_sub_eq_zero (int_mul_cancel_left hd hm) }) })

private theorem e2_nat_mul_pos {a b : Nat} (ha : 1 <= a) (hb : 1 <= b) : 1 <= a * b := (by { have m := Nat.mul_le_mul ha hb; rw [Nat.one_mul] at m; exact m })
def CLPDOffsetDivisorCert (n x d A B y z : Nat) : Prop :=
  And (1 <= x) (And (1 <= d) (And (1 <= A) (And (1 <= B) (And (1 <= y) (And (1 <= z)
    (And (4 * x = n + d)
      (And (A * B = (n * x) * (n * x))
        (And (d * y = A + n * x) (d * z = B + n * x)))))))))
private theorem e2_lt_sum {M P u v : Nat} (hM : 1 <= M) (hu : 1 <= u) (he : P * v = M * u + M * v) : M < P := (Or.elim (nat_trichotomy M P) (fun h => h) (fun hr => False.elim (by { have hle : P <= M := Or.elim hr (fun h0 => by { rw [h0]; exact Nat.le_refl _ }) (fun hg => nat_le_trans (nat_le_of_add_eq 1 rfl) hg); have hm := Nat.mul_le_mul_right v hle; rw [he, Nat.add_comm (M * u) (M * v)] at hm; exact nat_not_lt_of_le (Nat.le_refl _) (nat_le_trans (nat_add_le_add (Nat.le_refl _) (e2_nat_mul_pos hM hu)) hm) })))
private theorem e2_succ_eq {m P a : Nat} (ha : (m + 1) + a = P) : P = (a + 1) + m := (by { rw [<- ha, Nat.add_assoc m 1 a, Nat.add_comm 1 a, Nat.add_comm m (a + 1)] })
private theorem e2_not_lt_mul {d u v : Nat} (hd : 1 <= d) (he : d * u = d * v) (hlt : u < v) : False := (by { have hm := Nat.mul_le_mul_left d hlt; rw [Nat.mul_add d u 1, Nat.mul_one, he] at hm; exact nat_not_lt_of_le (Nat.le_refl _) (nat_le_trans (nat_add_le_add (Nat.le_refl (d * v)) hd) hm) })
private theorem e2_nat_cancel {d u v : Nat} (hd : 1 <= d) (he : d * u = d * v) : u = v := (Or.elim (nat_trichotomy u v) (fun h1 => False.elim (e2_not_lt_mul hd he h1)) (fun hr => Or.elim hr (fun h0 => h0) (fun h2 => False.elim (e2_not_lt_mul hd (Eq.symm he) h2))))
private theorem e2_esc_iff {n x y z d : Nat} (h4 : 4 * x = n + d) : (4 * x * y * z = n * (x * y + x * z + y * z)) <-> (d * y * z = (n * x) * (y + z)) := (by {
have hL : 4 * x * y * z = n * (y * z) + d * (y * z) := by { rw [Nat.mul_assoc (4 * x) y z, h4, Nat.add_mul n d (y * z)] };
have hR : n * (x * y + x * z + y * z) = n * (y * z) + (n * x) * (y + z) := by { rw [Nat.mul_add n (x * y + x * z) (y * z), Nat.add_comm (n * (x * y + x * z)) (n * (y * z)), <- Nat.mul_add x y z, <- Nat.mul_assoc n x (y + z)] };
exact Iff.intro (fun h => by { rw [hL, hR] at h; rw [Nat.mul_assoc d y z]; exact nat_add_left_cancel (n * (y * z)) _ _ h }) (fun h => by { rw [hL, hR, <- Nat.mul_assoc d y z, h] }) })
private theorem e2_div_iff {d M A B y z : Nat} (hd : 1 <= d) (hy : d * y = A + M) (hz : d * z = B + M) : (d * y * z = M * (y + z)) <-> (A * B = M * M) := (by {
have hid : d * (d * y * z) + M * M = d * (M * (y + z)) + A * B := by {
have h1 : (d * y) * (d * z) + M * M = (A + M) * (B + M) + M * M := by { rw [hy, hz] };
have hL : (d * y) * (d * z) = d * (d * y * z) := by { rw [<- Nat.mul_assoc (d * y) d z, Nat.mul_comm (d * y) d, Nat.mul_assoc d (d * y) z] };
rw [hL, Nat.add_mul A M (B + M), Nat.mul_add A B M, <- hz, Nat.add_assoc (A * B + A * M) (M * (d * z)) (M * M), Nat.add_comm (M * (d * z)) (M * M)] at h1;
rw [<- Nat.add_assoc (A * B + A * M) (M * M) (M * (d * z)), Nat.add_assoc (A * B) (A * M) (M * M), <- Nat.add_mul A M M, <- hy] at h1;
rw [Nat.mul_assoc d y M, Nat.mul_comm y M, <- Nat.mul_assoc M d z, Nat.mul_comm M d, Nat.mul_assoc d M z] at h1;
rw [Nat.add_assoc (A * B) (d * (M * y)) (d * (M * z)), <- Nat.mul_add d (M * y) (M * z), <- Nat.mul_add M y z, Nat.add_comm (A * B) (d * (M * (y + z)))] at h1; exact h1 };
exact (Iff.intro (fun h => Eq.symm (nat_add_left_cancel (d * (M * (y + z))) (M * M) (A * B) (by { have hi := hid; rw [h] at hi; exact hi })))
(fun h => e2_nat_cancel hd (nat_add_left_cancel (M * M) (d * (d * y * z)) (d * (M * (y + z))) (by { rw [Nat.add_comm (M * M) (d * (d * y * z)), hid, h, Nat.add_comm (d * (M * (y + z))) (M * M)] })))) })
theorem esc_iff_clpd_offset_divisor_ledger (n : Nat) (hn : 1 <= n) :
    ErdosStrausHolds n <->
      Exists (fun x : Nat => Exists (fun d : Nat => Exists (fun A : Nat => Exists (fun B : Nat =>
        Exists (fun y : Nat => Exists (fun z : Nat => CLPDOffsetDivisorCert n x d A B y z)))))) := (by {
exact (Iff.intro (fun he => Exists.elim he (fun x hx => Exists.elim hx (fun y hy => Exists.elim hy (fun z hw => Exists.elim (nat_exists_add_of_le (esc_term_lower_bound n x y z hn hw)) (fun d0 hd0 => by {
let d := d0 + 1; have hd : 1 <= d := nat_le_of_add_eq d0 (Nat.add_comm 1 d0);
have h4 : 4 * x = n + d := by { have s : (n + 1) + d0 = n + (d0 + 1) := by { rw [Nat.add_assoc n 1 d0, Nat.add_comm 1 d0] }; rw [<- s]; exact Eq.symm hd0 };
have hdyz := (e2_esc_iff h4).mp hw.2.2.2; have hnx := e2_nat_mul_pos hn hw.1;
have hgy : n * x < d * y := e2_lt_sum hnx hw.2.1 (by { rw [hdyz, Nat.mul_add (n * x) y z] });
have hgz : n * x < d * z := e2_lt_sum hnx hw.2.2.1 (by { rw [Nat.mul_assoc d z y, Nat.mul_comm z y, <- Nat.mul_assoc d y z, hdyz, Nat.mul_add (n * x) y z, Nat.add_comm ((n * x) * y) ((n * x) * z)] });
exact Exists.elim (nat_exists_add_of_le hgy) (fun a0 ha0 => Exists.elim (nat_exists_add_of_le hgz) (fun b0 hb0 =>
Exists.intro x (Exists.intro d (Exists.intro (a0 + 1) (Exists.intro (b0 + 1) (Exists.intro y (Exists.intro z
(And.intro hw.1 (And.intro hd (And.intro (nat_le_of_add_eq a0 (Nat.add_comm 1 a0)) (And.intro (nat_le_of_add_eq b0 (Nat.add_comm 1 b0))
(And.intro hw.2.1 (And.intro hw.2.2.1 (And.intro h4 (And.intro ((e2_div_iff hd (e2_succ_eq ha0) (e2_succ_eq hb0)).mp hdyz) (And.intro (e2_succ_eq ha0) (e2_succ_eq hb0))))))))))))))))) })))))
(fun hc0 => Exists.elim hc0 (fun x hx => Exists.elim hx (fun d hd => Exists.elim hd (fun A hA => Exists.elim hA (fun B hB => Exists.elim hB (fun y hy => Exists.elim hy (fun z hc =>
Exists.intro x (Exists.intro y (Exists.intro z (And.intro hc.1 (And.intro hc.2.2.2.2.1 (And.intro hc.2.2.2.2.2.1 ((e2_esc_iff hc.2.2.2.2.2.2.1).mpr ((e2_div_iff hc.2.1 hc.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2).mpr hc.2.2.2.2.2.2.2.1))))))) )))))))) })

theorem clpd_type2_offset_kernel
    (n d u v q : Nat)
    (_hn : 1 <= n) (_hd : 1 <= d) (hu : 1 <= u) (hv : 1 <= v) (hq : 1 <= q)
    (hoff : n + d = 4 * u * v)
    (hdvd : n * u * (v + 1) = d * q) :
    ErdosStrausHolds n := (Exists.intro (u * v) (Exists.intro q (Exists.intro (v * q) (And.intro (e2_nat_mul_pos hu hv) (And.intro hq (And.intro (e2_nat_mul_pos hv hq) (by {
have hl : 4 * (u * v) * q * (v * q) = (n + d) * (q * (v * q)) := by { rw [<- Nat.mul_assoc 4 u v, <- hoff, Nat.mul_assoc (n + d) q (v * q)] };
have hr1 : (u * v) * q + (u * v) * (v * q) = (u * (v + 1)) * (v * q) := by { rw [Nat.mul_add u v 1, Nat.mul_one, Nat.add_mul (u * v) u (v * q), Nat.mul_assoc u v q, Nat.add_comm (u * (v * q)) ((u * v) * (v * q))] };
have hr : n * ((u * v) * q + (u * v) * (v * q) + q * (v * q)) = (n + d) * (q * (v * q)) := by { rw [hr1, Nat.mul_add n ((u * (v + 1)) * (v * q)) (q * (v * q)), <- Nat.mul_assoc n (u * (v + 1)) (v * q), <- Nat.mul_assoc n u (v + 1), hdvd, Nat.mul_assoc d q (v * q), Nat.add_comm (d * (q * (v * q))) _, <- Nat.add_mul n d (q * (v * q))] };
rw [hl, hr] })))))))
theorem clpd_type1_abv_linear_kernel
    (n d a b v k : Nat)
    (hn : 1 <= n) (_hd : 1 <= d) (ha : 1 <= a) (hb : 1 <= b) (hv : 1 <= v) (hk : 1 <= k)
    (hoff : n + d = 4 * a * b * v)
    (hlin : n * b + a = d * k) :
    ErdosStrausHolds n := (let x := a * b * v; let y := a * v * k; let z := n * b * v * k;
Exists.intro x (Exists.intro y (Exists.intro z (And.intro (e2_nat_mul_pos (e2_nat_mul_pos ha hb) hv) (And.intro (e2_nat_mul_pos (e2_nat_mul_pos ha hv) hk) (And.intro (e2_nat_mul_pos (e2_nat_mul_pos (e2_nat_mul_pos hn hb) hv) hk) (by {
have hl : 4 * x * y * z = (n + d) * (y * z) := by { dsimp only [x]; rw [<- Nat.mul_assoc 4 (a * b) v, <- Nat.mul_assoc 4 a b, <- hoff, Nat.mul_assoc (n + d) y z] };
have hsum12 : x * y + x * z = y * (b * v * (n * b + a)) := by {
have t1 : x * y = y * (b * v * a) := by { dsimp only [x]; rw [Nat.mul_comm (a * b * v) y, Nat.mul_assoc a b v, Nat.mul_comm a (b * v)] };
have t2 : x * z = y * (b * v * (n * b)) := by { dsimp only [x, y, z]; rw [Nat.mul_assoc (n * b) v k, <- Nat.mul_assoc (a * b * v) (n * b) (v * k), Nat.mul_assoc a b v, Nat.mul_assoc a (b * v) (n * b), Nat.mul_assoc a ((b * v) * (n * b)) (v * k), Nat.mul_comm ((b * v) * (n * b)) (v * k), <- Nat.mul_assoc a (v * k) _, <- Nat.mul_assoc a v k] };
rw [t1, t2, <- Nat.mul_add y, <- Nat.mul_add (b * v) a (n * b), Nat.add_comm a (n * b)] };
have hr : n * (x * y + x * z + y * z) = (n + d) * (y * z) := by {
rw [hsum12, hlin, Nat.mul_add n (y * (b * v * (d * k))) (y * z), <- Nat.mul_assoc n y _, Nat.mul_comm n y, Nat.mul_assoc y n _];
have t3 : n * (b * v * (d * k)) = d * z := by { dsimp only [z]; rw [<- Nat.mul_assoc (b * v) d k, Nat.mul_comm (b * v) d, Nat.mul_assoc d (b * v) k, <- Nat.mul_assoc n d _, Nat.mul_comm n d, Nat.mul_assoc d n _, <- Nat.mul_assoc n (b * v) k, <- Nat.mul_assoc n b v] };
rw [t3, <- Nat.mul_assoc y d z, Nat.mul_comm y d, Nat.mul_assoc d y z, Nat.add_comm (d * (y * z)) (n * (y * z)), <- Nat.add_mul n d (y * z)] };
rw [hl, hr] })))))))
theorem clpd_mod3_eq_2_direct_identity
    (n q : Nat) (hn : 1 <= n) (hq_pos : 1 <= q) (hq : n + 1 = 3 * q) :
    ErdosStrausHolds n := (Exists.intro n (Exists.intro q (Exists.intro (n * q) (And.intro hn (And.intro hq_pos (And.intro (e2_nat_mul_pos hn hq_pos) (by {
have hr : n * q + n * (n * q) + q * (n * q) = 4 * q * (n * q) := by {
have t1 : n * q + n * (n * q) = (n + 1) * (n * q) := by { rw [Nat.add_mul n 1 (n * q), Nat.one_mul, Nat.add_comm (n * q) _] };
have s4 : 3 * q + q = 4 * q := by { have e : 4 = 3 + 1 := rfl; rw [e, Nat.add_mul 3 1 q, Nat.one_mul] };
rw [t1, hq, <- Nat.add_mul (3 * q) q (n * q), s4] };
rw [hr, <- Nat.mul_assoc n (4 * q) (n * q), <- Nat.mul_assoc n 4 q, Nat.mul_comm n 4] })))))))

-- =============================================================================

-- STAGE 3: 8-Rule Mod-840 Cascade, Mordell Reduction & n <= 10368 Closure

-- =============================================================================

-- BEGIN E3 BODY
def IsMordell840Residue (r : Nat) : Prop :=
  Or (r = 1) (Or (r = 121) (Or (r = 169) (Or (r = 289) (Or (r = 361) (r = 529)))))

def MordellPrimeOffsetConjecture : Prop :=
  forall p : Nat, IsPrimeNat p -> IsMordell840Residue (p % 840) -> ErdosStrausHolds p

private theorem e3_pos_add1 (a : Nat) : 1 <= a + 1 := nat_le_of_add_eq a (Nat.add_comm 1 a)
private theorem e3_mul_pos {a b : Nat} (ha : 1 <= a) (hb : 1 <= b) : 1 <= a * b := by {
  have m := Nat.mul_le_mul ha hb; rw [Nat.one_mul] at m; exact m }

private theorem e3_div_prime (p q : Nat) (hq : 1 <= q) (hp_esc : ErdosStrausHolds p) : ErdosStrausHolds (p * q) :=
  esc_mul_scale p q hq hp_esc

-- 8 Explicit Symbolic CLPD Residue-Class Rules
private theorem e3_rule_mod4_3 (q : Nat) : ErdosStrausHolds (4 * q + 3) :=
  let n := 4 * q + 3;
  clpd_type2_offset_kernel n 1 1 (q + 1) (n * (q + 2))
    (nat_le_of_add_eq (4 * q + 2) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (4 * q) 2 1] }))
    (Nat.le_refl 1) (Nat.le_refl 1) (e3_pos_add1 q)
    (e3_mul_pos (nat_le_of_add_eq (4 * q + 2) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (4 * q) 2 1] }))
                (nat_le_of_add_eq (q + 1) (by { rw [Nat.add_comm 1 _, Nat.add_assoc q 1 1] })))
    (by { dsimp only [n]; rw [Nat.mul_one, Nat.mul_add 4 q 1, Nat.mul_one, Nat.add_assoc (4 * q) 3 1] })
    (by { rw [Nat.mul_one, Nat.one_mul] })

private theorem e3_rule_mod3_2 (q : Nat) : ErdosStrausHolds (3 * q + 2) :=
  clpd_mod3_eq_2_direct_identity (3 * q + 2) (q + 1)
    (nat_le_of_add_eq (3 * q + 1) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (3 * q) 1 1] }))
    (e3_pos_add1 q)
    (by { rw [Nat.mul_add 3 q 1, Nat.mul_one, Nat.add_assoc (3 * q) 2 1] })

private theorem e3_rule_mod24_13 (m : Nat) : ErdosStrausHolds (24 * m + 13) :=
  let n := 24 * m + 13;
  clpd_type2_offset_kernel n 3 2 (3 * m + 2) (n * 2 * (m + 1))
    (nat_le_of_add_eq (24 * m + 12) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (24 * m) 12 1] }))
    (nat_le_of_add_eq 2 rfl) (nat_le_of_add_eq 1 rfl)
    (nat_le_of_add_eq (3 * m + 1) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (3 * m) 1 1] }))
    (e3_mul_pos (e3_mul_pos (nat_le_of_add_eq (24 * m + 12) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (24 * m) 12 1] })) (nat_le_of_add_eq 1 rfl)) (e3_pos_add1 m))
    (by { dsimp only [n]; have c8 : 4 * 2 = 8 := rfl; rw [c8, Nat.mul_add 8 (3 * m) 2, <- Nat.mul_assoc 8 3 m, Nat.add_assoc (24 * m) 13 3] })
    (by { have hv : (3 * m + 2) + 1 = 3 * (m + 1) := by { rw [Nat.mul_add 3 m 1, Nat.mul_one, Nat.add_assoc (3 * m) 2 1] };
          rw [hv, <- Nat.mul_assoc (n * 2) 3 (m + 1), Nat.mul_comm (n * 2) 3, Nat.mul_assoc 3 (n * 2) (m + 1)] })

private theorem e3_rule_mod120_97 (q : Nat) : ErdosStrausHolds (120 * q + 97) :=
  let n := 120 * q + 97;
  clpd_type2_offset_kernel n 3 5 (6 * q + 5) (n * 5 * (2 * q + 2))
    (nat_le_of_add_eq (120 * q + 96) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (120 * q) 96 1] }))
    (nat_le_of_add_eq 2 rfl) (nat_le_of_add_eq 4 rfl)
    (nat_le_of_add_eq (6 * q + 4) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (6 * q) 4 1] }))
    (e3_mul_pos (e3_mul_pos (nat_le_of_add_eq (120 * q + 96) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (120 * q) 96 1] })) (nat_le_of_add_eq 4 rfl))
                (nat_le_of_add_eq (2 * q + 1) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (2 * q) 1 1] })))
    (by { dsimp only [n]; have c20 : 4 * 5 = 20 := rfl; rw [c20, Nat.mul_add 20 (6 * q) 5, <- Nat.mul_assoc 20 6 q, Nat.add_assoc (120 * q) 97 3] })
    (by { have hv : (6 * q + 5) + 1 = 3 * (2 * q + 2) := by { rw [Nat.mul_add 3 (2 * q) 2, <- Nat.mul_assoc 3 2 q, Nat.add_assoc (6 * q) 5 1] };
          rw [hv, <- Nat.mul_assoc (n * 5) 3 (2 * q + 2), Nat.mul_comm (n * 5) 3, Nat.mul_assoc 3 (n * 5) (2 * q + 2)] })

private theorem e3_rule_mod120_73 (q : Nat) : ErdosStrausHolds (120 * q + 73) :=
  let n := 120 * q + 73;
  clpd_type1_abv_linear_kernel n 15 2 1 (15 * q + 11) (8 * q + 5)
    (nat_le_of_add_eq (120 * q + 72) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (120 * q) 72 1] }))
    (nat_le_of_add_eq 14 rfl) (nat_le_of_add_eq 1 rfl) (Nat.le_refl 1)
    (nat_le_of_add_eq (15 * q + 10) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (15 * q) 10 1] }))
    (nat_le_of_add_eq (8 * q + 4) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (8 * q) 4 1] }))
    (by { dsimp only [n]; have c8 : 4 * 2 * 1 = 8 := rfl; rw [c8, Nat.mul_add 8 (15 * q) 11, <- Nat.mul_assoc 8 15 q, Nat.add_assoc (120 * q) 73 15] })
    (by { dsimp only [n]; rw [Nat.mul_one, Nat.add_assoc (120 * q) 73 2, Nat.mul_add 15 (8 * q) 5, <- Nat.mul_assoc 15 8 q] })

private theorem e3_rule_mod28_17 (q : Nat) : ErdosStrausHolds (28 * q + 17) :=
  let n := 28 * q + 17;
  clpd_type2_offset_kernel n 7 1 (7 * q + 6) (n * (q + 1))
    (nat_le_of_add_eq (28 * q + 16) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (28 * q) 16 1] }))
    (nat_le_of_add_eq 6 rfl) (Nat.le_refl 1)
    (nat_le_of_add_eq (7 * q + 5) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (7 * q) 5 1] }))
    (e3_mul_pos (nat_le_of_add_eq (28 * q + 16) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (28 * q) 16 1] })) (e3_pos_add1 q))
    (by { dsimp only [n]; rw [Nat.mul_one, Nat.mul_add 4 (7 * q) 6, <- Nat.mul_assoc 4 7 q, Nat.add_assoc (28 * q) 17 7] })
    (by { rw [Nat.mul_one]; have hv : (7 * q + 6) + 1 = 7 * (q + 1) := by { rw [Nat.mul_add 7 q 1, Nat.mul_one, Nat.add_assoc (7 * q) 6 1] };
          rw [hv, <- Nat.mul_assoc n 7 (q + 1), Nat.mul_comm n 7, Nat.mul_assoc 7 n (q + 1)] })

private theorem e3_rule_mod56_33 (q : Nat) : ErdosStrausHolds (56 * q + 33) :=
  let n := 56 * q + 33;
  clpd_type1_abv_linear_kernel n 7 2 1 (7 * q + 5) (8 * q + 5)
    (nat_le_of_add_eq (56 * q + 32) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (56 * q) 32 1] }))
    (nat_le_of_add_eq 6 rfl) (nat_le_of_add_eq 1 rfl) (Nat.le_refl 1)
    (nat_le_of_add_eq (7 * q + 4) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (7 * q) 4 1] }))
    (nat_le_of_add_eq (8 * q + 4) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (8 * q) 4 1] }))
    (by { dsimp only [n]; have c8 : 4 * 2 * 1 = 8 := rfl; rw [c8, Nat.mul_add 8 (7 * q) 5, <- Nat.mul_assoc 8 7 q, Nat.add_assoc (56 * q) 33 7] })
    (by { dsimp only [n]; rw [Nat.mul_one, Nat.add_assoc (56 * q) 33 2, Nat.mul_add 7 (8 * q) 5, <- Nat.mul_assoc 7 8 q] })

private theorem e3_rule_mod28_13 (q : Nat) : ErdosStrausHolds (28 * q + 13) :=
  let n := 28 * q + 13;
  clpd_type1_abv_linear_kernel n 7 1 1 (7 * q + 5) (4 * q + 2)
    (nat_le_of_add_eq (28 * q + 12) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (28 * q) 12 1] }))
    (nat_le_of_add_eq 6 rfl) (Nat.le_refl 1) (Nat.le_refl 1)
    (nat_le_of_add_eq (7 * q + 4) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (7 * q) 4 1] }))
    (nat_le_of_add_eq (4 * q + 1) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (4 * q) 1 1] }))
    (by { dsimp only [n]; have c4 : 4 * 1 * 1 = 4 := rfl; rw [c4, Nat.mul_add 4 (7 * q) 5, <- Nat.mul_assoc 4 7 q, Nat.add_assoc (28 * q) 13 7] })
    (by { dsimp only [n]; rw [Nat.mul_one, Nat.add_assoc (28 * q) 13 1, Nat.mul_add 7 (4 * q) 2, <- Nat.mul_assoc 7 4 q] })

-- Step-by-Step Hierarchical Euclidean Decomposition Modulo 4 -> 8 -> 24 -> 120 -> 840
private theorem e3_mod120_1_branch (q4 : Nat) :
    Or (ErdosStrausHolds (120 * q4 + 1))
       (Exists (fun m : Nat => Or (120 * q4 + 1 = 840 * m + 1)
         (Or (120 * q4 + 1 = 840 * m + 121) (120 * q4 + 1 = 840 * m + 361)))) := by {
  have hd := Nat.div_add_mod q4 7;
  have hlt := Nat.mod_lt q4 (nat_le_of_add_eq 6 rfl);
  let m := q4 / 7;
  have h_arm : forall r : Nat, 7 * m + r = q4 -> r < 7 ->
      Or (ErdosStrausHolds (120 * q4 + 1))
         (Exists (fun m0 : Nat => Or (120 * q4 + 1 = 840 * m0 + 1)
           (Or (120 * q4 + 1 = 840 * m0 + 121) (120 * q4 + 1 = 840 * m0 + 361))))
  | 0, hq, _ => Or.inr (Exists.intro m (Or.inl (by { have hq0 : 7 * m = q4 := hq; rw [<- hq0, <- Nat.mul_assoc 120 7 m] })))
  | 1, hq, _ => Or.inr (Exists.intro m (Or.inr (Or.inl (by { rw [<- hq, Nat.mul_add 120 (7 * m) 1, <- Nat.mul_assoc 120 7 m, Nat.add_assoc (840 * m) 120 1] }))))
  | 2, hq, _ => Or.inl (by {
      have e : 120 * q4 + 1 = 28 * (30 * m + 8) + 17 := by {
        rw [<- hq, Nat.mul_add 120 (7 * m) 2, <- Nat.mul_assoc 120 7 m, Nat.add_assoc (840 * m) 240 1,
            Nat.mul_add 28 (30 * m) 8, <- Nat.mul_assoc 28 30 m, Nat.add_assoc (840 * m) 224 17] };
      rw [e]; exact e3_rule_mod28_17 (30 * m + 8) })
  | 3, hq, _ => Or.inr (Exists.intro m (Or.inr (Or.inr (by { rw [<- hq, Nat.mul_add 120 (7 * m) 3, <- Nat.mul_assoc 120 7 m, Nat.add_assoc (840 * m) 360 1] }))))
  | 4, hq, _ => Or.inl (by {
      have e : 120 * q4 + 1 = 56 * (15 * m + 8) + 33 := by {
        rw [<- hq, Nat.mul_add 120 (7 * m) 4, <- Nat.mul_assoc 120 7 m, Nat.add_assoc (840 * m) 480 1,
            Nat.mul_add 56 (15 * m) 8, <- Nat.mul_assoc 56 15 m, Nat.add_assoc (840 * m) 448 33] };
      rw [e]; exact e3_rule_mod56_33 (15 * m + 8) })
  | 5, hq, _ => Or.inl (by {
      have e : 120 * q4 + 1 = 28 * (30 * m + 21) + 13 := by {
        rw [<- hq, Nat.mul_add 120 (7 * m) 5, <- Nat.mul_assoc 120 7 m, Nat.add_assoc (840 * m) 600 1,
            Nat.mul_add 28 (30 * m) 21, <- Nat.mul_assoc 28 30 m, Nat.add_assoc (840 * m) 588 13] };
      rw [e]; exact e3_rule_mod28_13 (30 * m + 21) })
  | 6, hq, _ => Or.inl (by {
      have e : 120 * q4 + 1 = 7 * (120 * m + 103) := by {
        rw [<- hq, Nat.mul_add 120 (7 * m) 6, <- Nat.mul_assoc 120 7 m, Nat.add_assoc (840 * m) 720 1,
            Nat.mul_add 7 (120 * m) 103, <- Nat.mul_assoc 7 120 m] };
      rw [e]; exact e3_div_prime 7 (120 * m + 103) (nat_le_of_add_eq (120 * m + 102) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (120 * m) 102 1] })) esc_base_primes_2_3_5_7.2.2.2 })
  | r' + 7, _, hr_lt => False.elim (nat_not_lt_of_le (nat_le_of_add_eq r' (Nat.add_comm 7 r')) hr_lt);
  exact h_arm (q4 % 7) hd hlt }

private theorem e3_mod120_49_branch (q4 : Nat) :
    Or (ErdosStrausHolds (120 * q4 + 49))
       (Exists (fun m : Nat => Or (120 * q4 + 49 = 840 * m + 169)
         (Or (120 * q4 + 49 = 840 * m + 289) (120 * q4 + 49 = 840 * m + 529)))) := by {
  have hd := Nat.div_add_mod q4 7;
  have hlt := Nat.mod_lt q4 (nat_le_of_add_eq 6 rfl);
  let m := q4 / 7;
  have h_arm : forall r : Nat, 7 * m + r = q4 -> r < 7 ->
      Or (ErdosStrausHolds (120 * q4 + 49))
         (Exists (fun m0 : Nat => Or (120 * q4 + 49 = 840 * m0 + 169)
           (Or (120 * q4 + 49 = 840 * m0 + 289) (120 * q4 + 49 = 840 * m0 + 529))))
  | 0, hq, _ => Or.inl (by {
      have e : 120 * q4 + 49 = 7 * (120 * m + 7) := by {
        have hq0 : 7 * m = q4 := hq; rw [<- hq0, <- Nat.mul_assoc 120 7 m, Nat.mul_add 7 (120 * m) 7, <- Nat.mul_assoc 7 120 m] };
      rw [e]; exact e3_div_prime 7 (120 * m + 7) (nat_le_of_add_eq (120 * m + 6) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (120 * m) 6 1] })) esc_base_primes_2_3_5_7.2.2.2 })
  | 1, hq, _ => Or.inr (Exists.intro m (Or.inl (by { rw [<- hq, Nat.mul_add 120 (7 * m) 1, <- Nat.mul_assoc 120 7 m, Nat.add_assoc (840 * m) 120 49] })))
  | 2, hq, _ => Or.inr (Exists.intro m (Or.inr (Or.inl (by { rw [<- hq, Nat.mul_add 120 (7 * m) 2, <- Nat.mul_assoc 120 7 m, Nat.add_assoc (840 * m) 240 49] }))))
  | 3, hq, _ => Or.inl (by {
      have e : 120 * q4 + 49 = 28 * (30 * m + 14) + 17 := by {
        rw [<- hq, Nat.mul_add 120 (7 * m) 3, <- Nat.mul_assoc 120 7 m, Nat.add_assoc (840 * m) 360 49,
            Nat.mul_add 28 (30 * m) 14, <- Nat.mul_assoc 28 30 m, Nat.add_assoc (840 * m) 392 17] };
      rw [e]; exact e3_rule_mod28_17 (30 * m + 14) })
  | 4, hq, _ => Or.inr (Exists.intro m (Or.inr (Or.inr (by { rw [<- hq, Nat.mul_add 120 (7 * m) 4, <- Nat.mul_assoc 120 7 m, Nat.add_assoc (840 * m) 480 49] }))))
  | 5, hq, _ => Or.inl (by {
      have e : 120 * q4 + 49 = 56 * (15 * m + 11) + 33 := by {
        rw [<- hq, Nat.mul_add 120 (7 * m) 5, <- Nat.mul_assoc 120 7 m, Nat.add_assoc (840 * m) 600 49,
            Nat.mul_add 56 (15 * m) 11, <- Nat.mul_assoc 56 15 m, Nat.add_assoc (840 * m) 616 33] };
      rw [e]; exact e3_rule_mod56_33 (15 * m + 11) })
  | 6, hq, _ => Or.inl (by {
      have e : 120 * q4 + 49 = 28 * (30 * m + 27) + 13 := by {
        rw [<- hq, Nat.mul_add 120 (7 * m) 6, <- Nat.mul_assoc 120 7 m, Nat.add_assoc (840 * m) 720 49,
            Nat.mul_add 28 (30 * m) 27, <- Nat.mul_assoc 28 30 m, Nat.add_assoc (840 * m) 756 13] };
      rw [e]; exact e3_rule_mod28_13 (30 * m + 27) })
  | r' + 7, _, hr_lt => False.elim (nat_not_lt_of_le (nat_le_of_add_eq r' (Nat.add_comm 7 r')) hr_lt);
  exact h_arm (q4 % 7) hd hlt }

private theorem e3_mod24_1_branch (q3 : Nat) :
    Or (ErdosStrausHolds (24 * q3 + 1))
       (Exists (fun m : Nat => Or (24 * q3 + 1 = 840 * m + 1) (Or (24 * q3 + 1 = 840 * m + 121)
         (Or (24 * q3 + 1 = 840 * m + 169) (Or (24 * q3 + 1 = 840 * m + 289)
           (Or (24 * q3 + 1 = 840 * m + 361) (24 * q3 + 1 = 840 * m + 529))))))) := by {
  have hd := Nat.div_add_mod q3 5;
  have hlt := Nat.mod_lt q3 (nat_le_of_add_eq 4 rfl);
  let q4 := q3 / 5;
  have h_arm : forall r : Nat, 5 * q4 + r = q3 -> r < 5 ->
      Or (ErdosStrausHolds (24 * q3 + 1))
         (Exists (fun m : Nat => Or (24 * q3 + 1 = 840 * m + 1) (Or (24 * q3 + 1 = 840 * m + 121)
           (Or (24 * q3 + 1 = 840 * m + 169) (Or (24 * q3 + 1 = 840 * m + 289)
             (Or (24 * q3 + 1 = 840 * m + 361) (24 * q3 + 1 = 840 * m + 529)))))))
  | 0, hq, _ => by {
      have e : 24 * q3 + 1 = 120 * q4 + 1 := by { have hq0 : 5 * q4 = q3 := hq; rw [<- hq0, <- Nat.mul_assoc 24 5 q4] };
      rw [e];
      exact Or.elim (e3_mod120_1_branch q4) (fun h => Or.inl h)
        (fun hm => Or.inr (Exists.elim hm (fun m h3 => Exists.intro m
          (Or.elim h3 (fun a => Or.inl a) (fun b => Or.elim b
            (fun c => Or.inr (Or.inl c))
            (fun d => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl d)))))))))) }
  | 1, hq, _ => Or.inl (by {
      have e : 24 * q3 + 1 = 5 * (24 * q4 + 5) := by {
        rw [<- hq, Nat.mul_add 24 (5 * q4) 1, <- Nat.mul_assoc 24 5 q4, Nat.add_assoc (120 * q4) 24 1,
            Nat.mul_add 5 (24 * q4) 5, <- Nat.mul_assoc 5 24 q4] };
      rw [e]; exact e3_div_prime 5 (24 * q4 + 5) (nat_le_of_add_eq (24 * q4 + 4) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (24 * q4) 4 1] })) esc_base_primes_2_3_5_7.2.2.1 })
  | 2, hq, _ => by {
      have e : 24 * q3 + 1 = 120 * q4 + 49 := by {
        rw [<- hq, Nat.mul_add 24 (5 * q4) 2, <- Nat.mul_assoc 24 5 q4, Nat.add_assoc (120 * q4) 48 1] };
      rw [e];
      exact Or.elim (e3_mod120_49_branch q4) (fun h => Or.inl h)
        (fun hm => Or.inr (Exists.elim hm (fun m h3 => Exists.intro m
          (Or.elim h3 (fun a => Or.inr (Or.inr (Or.inl a))) (fun b => Or.elim b
            (fun c => Or.inr (Or.inr (Or.inr (Or.inl c))))
            (fun d => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr d)))))))))) }
  | 3, hq, _ => Or.inl (by {
      have e : 24 * q3 + 1 = 120 * q4 + 73 := by {
        rw [<- hq, Nat.mul_add 24 (5 * q4) 3, <- Nat.mul_assoc 24 5 q4, Nat.add_assoc (120 * q4) 72 1] };
      rw [e]; exact e3_rule_mod120_73 q4 })
  | 4, hq, _ => Or.inl (by {
      have e : 24 * q3 + 1 = 120 * q4 + 97 := by {
        rw [<- hq, Nat.mul_add 24 (5 * q4) 4, <- Nat.mul_assoc 24 5 q4, Nat.add_assoc (120 * q4) 96 1] };
      rw [e]; exact e3_rule_mod120_97 q4 })
  | r' + 5, _, hr_lt => False.elim (nat_not_lt_of_le (nat_le_of_add_eq r' (Nat.add_comm 5 r')) hr_lt);
  exact h_arm (q3 % 5) hd hlt }

private theorem e3_mod8_5_branch (q2 : Nat) : ErdosStrausHolds (8 * q2 + 5) := by {
  have hd := Nat.div_add_mod q2 3;
  have hlt := Nat.mod_lt q2 (nat_le_of_add_eq 2 rfl);
  let m := q2 / 3;
  have h_arm : forall r : Nat, 3 * m + r = q2 -> r < 3 -> ErdosStrausHolds (8 * q2 + 5)
  | 0, hq, _ => by {
      have e : 8 * q2 + 5 = 3 * (8 * m + 1) + 2 := by {
        have hq0 : 3 * m = q2 := hq; rw [<- hq0, <- Nat.mul_assoc 8 3 m, Nat.mul_add 3 (8 * m) 1, <- Nat.mul_assoc 3 8 m, Nat.add_assoc (24 * m) 3 2] };
      rw [e]; exact e3_rule_mod3_2 (8 * m + 1) }
  | 1, hq, _ => by {
      have e : 8 * q2 + 5 = 24 * m + 13 := by {
        rw [<- hq, Nat.mul_add 8 (3 * m) 1, <- Nat.mul_assoc 8 3 m, Nat.add_assoc (24 * m) 8 5] };
      rw [e]; exact e3_rule_mod24_13 m }
  | 2, hq, _ => by {
      have e : 8 * q2 + 5 = 3 * (8 * m + 7) := by {
        rw [<- hq, Nat.mul_add 8 (3 * m) 2, <- Nat.mul_assoc 8 3 m, Nat.add_assoc (24 * m) 16 5,
            Nat.mul_add 3 (8 * m) 7, <- Nat.mul_assoc 3 8 m] };
      rw [e]; exact e3_div_prime 3 (8 * m + 7) (nat_le_of_add_eq (8 * m + 6) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (8 * m) 6 1] })) esc_base_primes_2_3_5_7.2.1 }
  | r' + 3, _, hr_lt => False.elim (nat_not_lt_of_le (nat_le_of_add_eq r' (Nat.add_comm 3 r')) hr_lt);
  exact h_arm (q2 % 3) hd hlt }

private theorem e3_mod8_1_branch (q2 : Nat) :
    Or (ErdosStrausHolds (8 * q2 + 1))
       (Exists (fun m : Nat => Or (8 * q2 + 1 = 840 * m + 1) (Or (8 * q2 + 1 = 840 * m + 121)
         (Or (8 * q2 + 1 = 840 * m + 169) (Or (8 * q2 + 1 = 840 * m + 289)
           (Or (8 * q2 + 1 = 840 * m + 361) (8 * q2 + 1 = 840 * m + 529))))))) := by {
  have hd := Nat.div_add_mod q2 3;
  have hlt := Nat.mod_lt q2 (nat_le_of_add_eq 2 rfl);
  let q3 := q2 / 3;
  have h_arm : forall r : Nat, 3 * q3 + r = q2 -> r < 3 ->
      Or (ErdosStrausHolds (8 * q2 + 1))
         (Exists (fun m : Nat => Or (8 * q2 + 1 = 840 * m + 1) (Or (8 * q2 + 1 = 840 * m + 121)
           (Or (8 * q2 + 1 = 840 * m + 169) (Or (8 * q2 + 1 = 840 * m + 289)
             (Or (8 * q2 + 1 = 840 * m + 361) (8 * q2 + 1 = 840 * m + 529)))))))
  | 0, hq, _ => by {
      have e : 8 * q2 + 1 = 24 * q3 + 1 := by { have hq0 : 3 * q3 = q2 := hq; rw [<- hq0, <- Nat.mul_assoc 8 3 q3] };
      rw [e]; exact e3_mod24_1_branch q3 }
  | 1, hq, _ => Or.inl (by {
      have e : 8 * q2 + 1 = 3 * (8 * q3 + 3) := by {
        rw [<- hq, Nat.mul_add 8 (3 * q3) 1, <- Nat.mul_assoc 8 3 q3, Nat.add_assoc (24 * q3) 8 1,
            Nat.mul_add 3 (8 * q3) 3, <- Nat.mul_assoc 3 8 q3] };
      rw [e]; exact e3_div_prime 3 (8 * q3 + 3) (nat_le_of_add_eq (8 * q3 + 2) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (8 * q3) 2 1] })) esc_base_primes_2_3_5_7.2.1 })
  | 2, hq, _ => Or.inl (by {
      have e : 8 * q2 + 1 = 3 * (8 * q3 + 5) + 2 := by {
        rw [<- hq, Nat.mul_add 8 (3 * q3) 2, <- Nat.mul_assoc 8 3 q3, Nat.add_assoc (24 * q3) 16 1,
            Nat.mul_add 3 (8 * q3) 5, <- Nat.mul_assoc 3 8 q3, Nat.add_assoc (24 * q3) 15 2] };
      rw [e]; exact e3_rule_mod3_2 (8 * q3 + 5) })
  | r' + 3, _, hr_lt => False.elim (nat_not_lt_of_le (nat_le_of_add_eq r' (Nat.add_comm 3 r')) hr_lt);
  exact h_arm (q2 % 3) hd hlt }

-- ESC-11: Complete Mod-840 CLPD Dichotomy (Solves 834/840 Classes, Isolating Exact 6 Mordell Squares)
theorem clpd_mod840_complete_dichotomy (n : Nat) (hn : 2 <= n) :
    Or (ErdosStrausHolds n)
       (Exists (fun m : Nat => Or (n = 840 * m + 1) (Or (n = 840 * m + 121)
         (Or (n = 840 * m + 169) (Or (n = 840 * m + 289)
           (Or (n = 840 * m + 361) (n = 840 * m + 529))))))) := by {
  have hd4 := Nat.div_add_mod n 4;
  have hlt4 := Nat.mod_lt n (nat_le_of_add_eq 3 rfl);
  let q1 := n / 4;
  have h_arm4 : forall r : Nat, 4 * q1 + r = n -> r < 4 ->
      Or (ErdosStrausHolds n)
         (Exists (fun m : Nat => Or (n = 840 * m + 1) (Or (n = 840 * m + 121)
           (Or (n = 840 * m + 169) (Or (n = 840 * m + 289)
             (Or (n = 840 * m + 361) (n = 840 * m + 529)))))))
  | 0, hq, _ => Or.inl (by {
      have hq0 : 4 * q1 = n := hq;
      have hq1_pos : 1 <= q1 := by { cases hq1 : q1 with | zero => rw [hq1, Nat.mul_zero] at hq0; rw [<- hq0] at hn; exact False.elim (nat_not_lt_of_le hn (nat_le_of_add_eq 1 rfl)) | succ k => exact e3_pos_add1 k };
      have e : n = 2 * (2 * q1) := by { rw [<- hq0, <- Nat.mul_assoc 2 2 q1] };
      rw [e]; exact e3_div_prime 2 (2 * q1) (e3_mul_pos (nat_le_of_add_eq 1 rfl) hq1_pos) esc_base_primes_2_3_5_7.1 })
  | 1, hq, _ => by {
      have hd2 := Nat.div_add_mod q1 2;
      have hlt2 := Nat.mod_lt q1 (nat_le_of_add_eq 1 rfl);
      let q2 := q1 / 2;
      have h_arm2 : forall b : Nat, 2 * q2 + b = q1 -> b < 2 ->
          Or (ErdosStrausHolds n)
             (Exists (fun m : Nat => Or (n = 840 * m + 1) (Or (n = 840 * m + 121)
               (Or (n = 840 * m + 169) (Or (n = 840 * m + 289)
                 (Or (n = 840 * m + 361) (n = 840 * m + 529)))))))
      | 0, hb, _ => by {
          have e : n = 8 * q2 + 1 := by { have hb0 : 2 * q2 = q1 := hb; rw [<- hq, <- hb0, <- Nat.mul_assoc 4 2 q2] };
          rw [e]; exact e3_mod8_1_branch q2 }
      | 1, hb, _ => Or.inl (by {
          have e : n = 8 * q2 + 5 := by { rw [<- hq, <- hb, Nat.mul_add 4 (2 * q2) 1, <- Nat.mul_assoc 4 2 q2, Nat.add_assoc (8 * q2) 4 1] };
          rw [e]; exact e3_mod8_5_branch q2 })
      | b' + 2, _, hb_lt => False.elim (nat_not_lt_of_le (nat_le_of_add_eq b' (Nat.add_comm 2 b')) hb_lt);
      exact h_arm2 (q1 % 2) hd2 hlt2 }
  | 2, hq, _ => Or.inl (by {
      have e : n = 2 * (2 * q1 + 1) := by { rw [<- hq, Nat.mul_add 2 (2 * q1) 1, <- Nat.mul_assoc 2 2 q1] };
      rw [e]; exact e3_div_prime 2 (2 * q1 + 1) (e3_pos_add1 (2 * q1)) esc_base_primes_2_3_5_7.1 })
  | 3, hq, _ => Or.inl (by { rw [<- hq]; exact e3_rule_mod4_3 q1 })
  | r' + 4, _, hr_lt => False.elim (nat_not_lt_of_le (nat_le_of_add_eq r' (Nat.add_comm 4 r')) hr_lt);
  exact h_arm4 (n % 4) hd4 hlt4 }

private theorem e3_mod_840_eq (m r : Nat) (hr : r < 840) : (840 * m + r) % 840 = r := by {
  let q := (840 * m + r) / 840; let rem := (840 * m + r) % 840;
  have h1 : 840 * q + rem = 840 * m + r := Nat.div_add_mod (840 * m + r) 840;
  have hrem_lt : rem < 840 := Nat.mod_lt (840 * m + r) (nat_le_of_add_eq 839 rfl);
  have hq_eq : q = m := Or.elim (nat_trichotomy q m)
    (fun hlt => False.elim (by {
      have hm1 := Nat.mul_le_mul_left 840 hlt;
      rw [Nat.mul_succ 840 q] at hm1;
      have h2 : 840 * q + rem < 840 * q + 840 := nat_add_le_add (Nat.le_refl _) hrem_lt;
      have hsum : 840 * m <= 840 * m + r := nat_le_of_add_eq r rfl;
      rw [<- h1] at hsum;
      exact nat_not_lt_of_le (nat_le_trans hm1 hsum) h2 }))
    (fun hrest => Or.elim hrest (fun he => he) (fun hgt => False.elim (by {
      have hm1 := Nat.mul_le_mul_left 840 hgt;
      rw [Nat.mul_succ 840 m] at hm1;
      have h2 : 840 * m + r < 840 * m + 840 := nat_add_le_add (Nat.le_refl _) hr;
      have hsum : 840 * q <= 840 * q + rem := nat_le_of_add_eq rem rfl;
      rw [h1] at hsum;
      exact nat_not_lt_of_le (nat_le_trans hm1 hsum) h2 })));
  rw [hq_eq] at h1;
  exact nat_add_left_cancel (840 * m) rem r h1 }

-- ESC-12: Reduction of Global Erdos-Straus Conjecture to Primes in Mordell's 6 Classes
theorem mordell_prime_conjecture_implies_global_erdos_straus
    (hmordell : MordellPrimeOffsetConjecture) :
    forall n : Nat, 2 <= n -> ErdosStrausHolds n :=
  esc_reduces_to_odd_primes (fun p hp hp3 =>
    Or.elim (clpd_mod840_complete_dichotomy p (nat_le_trans (nat_le_of_add_eq 1 rfl) hp3))
      (fun hesc => hesc)
      (fun hm => Exists.elim hm (fun m h6 => hmordell p hp (
        Or.elim h6 (fun e1 => Or.inl (by { rw [e1]; exact e3_mod_840_eq m 1 (nat_le_of_add_eq 838 rfl) }))
          (fun h5 => Or.elim h5 (fun e2 => Or.inr (Or.inl (by { rw [e2]; exact e3_mod_840_eq m 121 (nat_le_of_add_eq 718 rfl) })))
            (fun h4 => Or.elim h4 (fun e3 => Or.inr (Or.inr (Or.inl (by { rw [e3]; exact e3_mod_840_eq m 169 (nat_le_of_add_eq 670 rfl) }))))
              (fun h3 => Or.elim h3 (fun e4 => Or.inr (Or.inr (Or.inr (Or.inl (by { rw [e4]; exact e3_mod_840_eq m 289 (nat_le_of_add_eq 550 rfl) })))))
                (fun h2 => Or.elim h2 (fun e5 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by { rw [e5]; exact e3_mod_840_eq m 361 (nat_le_of_add_eq 478 rfl) }))))))
                  (fun e6 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by { rw [e6]; exact e3_mod_840_eq m 529 (nat_le_of_add_eq 310 rfl) }))))))))))))))

private theorem e3_cert (n x y z : Nat) (hx : 1 <= x) (hy : 1 <= y) (hz : 1 <= z)
    (heq : 4 * x * y * z = n * (x * y + x * z + y * z)) : ErdosStrausHolds n :=
  Exists.intro x (Exists.intro y (Exists.intro z (And.intro hx (And.intro hy (And.intro hz heq)))))

private theorem e3_not_prime_comp (p a b : Nat) (ha2 : 2 <= a) (hb2 : 2 <= b)
    (hab : p = a * b) (hp : IsPrimeNat p) : False :=
  Or.elim (hp.2 a (Exists.intro b hab))
    (fun ha1 => by { rw [ha1] at ha2; exact nat_not_lt_of_le ha2 (Nat.le_refl 2) })
    (fun hap => by {
      have hm := Nat.mul_le_mul_left a hb2;
      rw [<- hab, <- hap] at hm;
      have h2a : a + 2 <= a * 2 := by {
        have s : a * 2 = a + a := by { have t : 2 = 1 + 1 := rfl; rw [t, Nat.mul_add, Nat.mul_one] };
        rw [s]; exact nat_add_le_add (Nat.le_refl a) ha2 };
      exact nat_not_lt_of_le (nat_le_trans h2a hm) (nat_le_of_add_eq 1 rfl) })

private theorem e3_mordell_r1 (p : Nat) (hp : IsPrimeNat p) (hle : p <= 10368) :
    forall m : Nat, p = 840 * m + 1 -> ErdosStrausHolds p
| 0, hp_eq => False.elim (by { have h2 := hp.1; rw [hp_eq] at h2; exact nat_not_lt_of_le h2 (Nat.le_refl 2) })
| 1, hp_eq => False.elim (e3_not_prime_comp p 29 29 (nat_le_of_add_eq 27 rfl) (nat_le_of_add_eq 27 rfl) (Eq.trans hp_eq rfl) hp)
| 2, hp_eq => False.elim (e3_not_prime_comp p 41 41 (nat_le_of_add_eq 39 rfl) (nat_le_of_add_eq 39 rfl) (Eq.trans hp_eq rfl) hp)
| 3, hp_eq => by { rw [hp_eq]; exact e3_cert 2521 636 70588 5611746 (nat_le_of_add_eq 635 rfl) (nat_le_of_add_eq 70587 rfl) (nat_le_of_add_eq 5611745 rfl) rfl }
| 4, hp_eq => by { rw [hp_eq]; exact e3_cert 3361 841 974690 28266010 (nat_le_of_add_eq 840 rfl) (nat_le_of_add_eq 974689 rfl) (nat_le_of_add_eq 28266009 rfl) rfl }
| 5, hp_eq => by { rw [hp_eq]; exact e3_cert 4201 1053 403296 141556896 (nat_le_of_add_eq 1052 rfl) (nat_le_of_add_eq 403295 rfl) (nat_le_of_add_eq 141556895 rfl) rfl }
| 6, hp_eq => False.elim (e3_not_prime_comp p 71 71 (nat_le_of_add_eq 69 rfl) (nat_le_of_add_eq 69 rfl) (Eq.trans hp_eq rfl) hp)
| 7, hp_eq => by { rw [hp_eq]; exact e3_cert 5881 1473 788054 1160803542 (nat_le_of_add_eq 1472 rfl) (nat_le_of_add_eq 788053 rfl) (nat_le_of_add_eq 1160803541 rfl) rfl }
| 8, hp_eq => False.elim (e3_not_prime_comp p 11 611 (nat_le_of_add_eq 9 rfl) (nat_le_of_add_eq 609 rfl) (Eq.trans hp_eq rfl) hp)
| 9, hp_eq => by { rw [hp_eq]; exact e3_cert 7561 1895 756100 286561900 (nat_le_of_add_eq 1894 rfl) (nat_le_of_add_eq 756099 rfl) (nat_le_of_add_eq 286561899 rfl) rfl }
| 10, hp_eq => False.elim (e3_not_prime_comp p 31 271 (nat_le_of_add_eq 29 rfl) (nat_le_of_add_eq 269 rfl) (Eq.trans hp_eq rfl) hp)
| 11, hp_eq => by { rw [hp_eq]; exact e3_cert 9241 2312 3141940 106825960 (nat_le_of_add_eq 2311 rfl) (nat_le_of_add_eq 3141939 rfl) (nat_le_of_add_eq 106825959 rfl) rfl }
| 12, hp_eq => False.elim (e3_not_prime_comp p 17 593 (nat_le_of_add_eq 15 rfl) (nat_le_of_add_eq 591 rfl) (Eq.trans hp_eq rfl) hp)
| m' + 13, hp_eq => False.elim (by { rw [hp_eq] at hle; have hbig : 10369 <= 840 * (m' + 13) + 1 := by { rw [Nat.mul_add 840 m' 13]; exact nat_le_of_add_eq (840 * m' + 552) (by { have c : 10369 + (840 * m' + 552) = 840 * m' + (10369 + 552) := by { rw [<- Nat.add_assoc 10369 (840 * m') 552, Nat.add_comm 10369 (840 * m'), Nat.add_assoc] }; have c2 : 10369 + 552 = 840 * 13 + 1 := rfl; rw [c, c2, Nat.add_assoc (840 * m') (840 * 13) 1] }) }; exact nat_not_lt_of_le hle hbig })

private theorem e3_mordell_r121 (p : Nat) (hp : IsPrimeNat p) (hle : p <= 10368) :
    forall m : Nat, p = 840 * m + 121 -> ErdosStrausHolds p
| 0, hp_eq => False.elim (e3_not_prime_comp p 11 11 (nat_le_of_add_eq 9 rfl) (nat_le_of_add_eq 9 rfl) (Eq.trans hp_eq rfl) hp)
| 1, hp_eq => False.elim (e3_not_prime_comp p 31 31 (nat_le_of_add_eq 29 rfl) (nat_le_of_add_eq 29 rfl) (Eq.trans hp_eq rfl) hp)
| 2, hp_eq => by { rw [hp_eq]; exact e3_cert 1801 451 277354 11371514 (nat_le_of_add_eq 450 rfl) (nat_le_of_add_eq 277353 rfl) (nat_le_of_add_eq 11371513 rfl) rfl }
| 3, hp_eq => False.elim (e3_not_prime_comp p 19 139 (nat_le_of_add_eq 17 rfl) (nat_le_of_add_eq 137 rfl) (Eq.trans hp_eq rfl) hp)
| 4, hp_eq => False.elim (e3_not_prime_comp p 59 59 (nat_le_of_add_eq 57 rfl) (nat_le_of_add_eq 57 rfl) (Eq.trans hp_eq rfl) hp)
| 5, hp_eq => False.elim (e3_not_prime_comp p 29 149 (nat_le_of_add_eq 27 rfl) (nat_le_of_add_eq 147 rfl) (Eq.trans hp_eq rfl) hp)
| 6, hp_eq => False.elim (e3_not_prime_comp p 13 397 (nat_le_of_add_eq 11 rfl) (nat_le_of_add_eq 395 rfl) (Eq.trans hp_eq rfl) hp)
| 7, hp_eq => False.elim (e3_not_prime_comp p 17 353 (nat_le_of_add_eq 15 rfl) (nat_le_of_add_eq 351 rfl) (Eq.trans hp_eq rfl) hp)
| 8, hp_eq => by { rw [hp_eq]; exact e3_cert 6841 1711 3967780 234099020 (nat_le_of_add_eq 1710 rfl) (nat_le_of_add_eq 3967779 rfl) (nat_le_of_add_eq 234099019 rfl) rfl }
| 9, hp_eq => by { rw [hp_eq]; exact e3_cert 7681 1921 4961926 560697638 (nat_le_of_add_eq 1920 rfl) (nat_le_of_add_eq 4961925 rfl) (nat_le_of_add_eq 560697637 rfl) rfl }
| 10, hp_eq => by { rw [hp_eq]; exact e3_cert 8521 2132 2595255 3626723528220 (nat_le_of_add_eq 2131 rfl) (nat_le_of_add_eq 2595254 rfl) (nat_le_of_add_eq 3626723528219 rfl) rfl }
| 11, hp_eq => False.elim (e3_not_prime_comp p 11 851 (nat_le_of_add_eq 9 rfl) (nat_le_of_add_eq 849 rfl) (Eq.trans hp_eq rfl) hp)
| 12, hp_eq => False.elim (e3_not_prime_comp p 101 101 (nat_le_of_add_eq 99 rfl) (nat_le_of_add_eq 99 rfl) (Eq.trans hp_eq rfl) hp)
| m' + 13, hp_eq => False.elim (by { rw [hp_eq] at hle; have hbig : 10369 <= 840 * (m' + 13) + 121 := by { rw [Nat.mul_add 840 m' 13]; exact nat_le_of_add_eq (840 * m' + 672) (by { have c : 10369 + (840 * m' + 672) = 840 * m' + (10369 + 672) := by { rw [<- Nat.add_assoc 10369 (840 * m') 672, Nat.add_comm 10369 (840 * m'), Nat.add_assoc] }; have c2 : 10369 + 672 = 840 * 13 + 121 := rfl; rw [c, c2, Nat.add_assoc (840 * m') (840 * 13) 121] }) }; exact nat_not_lt_of_le hle hbig })

private theorem e3_mordell_r169 (p : Nat) (hp : IsPrimeNat p) (hle : p <= 10368) :
    forall m : Nat, p = 840 * m + 169 -> ErdosStrausHolds p
| 0, hp_eq => False.elim (e3_not_prime_comp p 13 13 (nat_le_of_add_eq 11 rfl) (nat_le_of_add_eq 11 rfl) (Eq.trans hp_eq rfl) hp)
| 1, hp_eq => by { rw [hp_eq]; exact e3_cert 1009 253 88792 2042216 (nat_le_of_add_eq 252 rfl) (nat_le_of_add_eq 88791 rfl) (nat_le_of_add_eq 2042215 rfl) rfl }
| 2, hp_eq => False.elim (e3_not_prime_comp p 43 43 (nat_le_of_add_eq 41 rfl) (nat_le_of_add_eq 41 rfl) (Eq.trans hp_eq rfl) hp)
| 3, hp_eq => by { rw [hp_eq]; exact e3_cert 2689 676 121186 8472598004 (nat_le_of_add_eq 675 rfl) (nat_le_of_add_eq 121185 rfl) (nat_le_of_add_eq 8472598003 rfl) rfl }
| 4, hp_eq => by { rw [hp_eq]; exact e3_cert 3529 884 458770 15598180 (nat_le_of_add_eq 883 rfl) (nat_le_of_add_eq 458769 rfl) (nat_le_of_add_eq 15598179 rfl) rfl }
| 5, hp_eq => False.elim (e3_not_prime_comp p 17 257 (nat_le_of_add_eq 15 rfl) (nat_le_of_add_eq 255 rfl) (Eq.trans hp_eq rfl) hp)
| 6, hp_eq => by { rw [hp_eq]; exact e3_cert 5209 1305 656334 10574270 (nat_le_of_add_eq 1304 rfl) (nat_le_of_add_eq 656333 rfl) (nat_le_of_add_eq 10574269 rfl) rfl }
| 7, hp_eq => False.elim (e3_not_prime_comp p 23 263 (nat_le_of_add_eq 21 rfl) (nat_le_of_add_eq 261 rfl) (Eq.trans hp_eq rfl) hp)
| 8, hp_eq => False.elim (e3_not_prime_comp p 83 83 (nat_le_of_add_eq 81 rfl) (nat_le_of_add_eq 81 rfl) (Eq.trans hp_eq rfl) hp)
| 9, hp_eq => False.elim (e3_not_prime_comp p 59 131 (nat_le_of_add_eq 57 rfl) (nat_le_of_add_eq 129 rfl) (Eq.trans hp_eq rfl) hp)
| 10, hp_eq => False.elim (e3_not_prime_comp p 11 779 (nat_le_of_add_eq 9 rfl) (nat_le_of_add_eq 777 rfl) (Eq.trans hp_eq rfl) hp)
| 11, hp_eq => False.elim (e3_not_prime_comp p 97 97 (nat_le_of_add_eq 95 rfl) (nat_le_of_add_eq 95 rfl) (Eq.trans hp_eq rfl) hp)
| 12, hp_eq => False.elim (e3_not_prime_comp p 37 277 (nat_le_of_add_eq 35 rfl) (nat_le_of_add_eq 275 rfl) (Eq.trans hp_eq rfl) hp)
| m' + 13, hp_eq => False.elim (by { rw [hp_eq] at hle; have hbig : 10369 <= 840 * (m' + 13) + 169 := by { rw [Nat.mul_add 840 m' 13]; exact nat_le_of_add_eq (840 * m' + 720) (by { have c : 10369 + (840 * m' + 720) = 840 * m' + (10369 + 720) := by { rw [<- Nat.add_assoc 10369 (840 * m') 720, Nat.add_comm 10369 (840 * m'), Nat.add_assoc] }; have c2 : 10369 + 720 = 840 * 13 + 169 := rfl; rw [c, c2, Nat.add_assoc (840 * m') (840 * 13) 169] }) }; exact nat_not_lt_of_le hle hbig })

private theorem e3_mordell_r289 (p : Nat) (hp : IsPrimeNat p) (hle : p <= 10368) :
    forall m : Nat, p = 840 * m + 289 -> ErdosStrausHolds p
| 0, hp_eq => False.elim (e3_not_prime_comp p 17 17 (nat_le_of_add_eq 15 rfl) (nat_le_of_add_eq 15 rfl) (Eq.trans hp_eq rfl) hp)
| 1, hp_eq => by { rw [hp_eq]; exact e3_cert 1129 285 29354 8365890 (nat_le_of_add_eq 284 rfl) (nat_le_of_add_eq 29353 rfl) (nat_le_of_add_eq 8365889 rfl) rfl }
| 2, hp_eq => False.elim (e3_not_prime_comp p 11 179 (nat_le_of_add_eq 9 rfl) (nat_le_of_add_eq 177 rfl) (Eq.trans hp_eq rfl) hp)
| 3, hp_eq => False.elim (e3_not_prime_comp p 53 53 (nat_le_of_add_eq 51 rfl) (nat_le_of_add_eq 51 rfl) (Eq.trans hp_eq rfl) hp)
| 4, hp_eq => False.elim (e3_not_prime_comp p 41 89 (nat_le_of_add_eq 39 rfl) (nat_le_of_add_eq 87 rfl) (Eq.trans hp_eq rfl) hp)
| 5, hp_eq => False.elim (e3_not_prime_comp p 67 67 (nat_le_of_add_eq 65 rfl) (nat_le_of_add_eq 65 rfl) (Eq.trans hp_eq rfl) hp)
| 6, hp_eq => False.elim (e3_not_prime_comp p 73 73 (nat_le_of_add_eq 71 rfl) (nat_le_of_add_eq 71 rfl) (Eq.trans hp_eq rfl) hp)
| 7, hp_eq => False.elim (e3_not_prime_comp p 31 199 (nat_le_of_add_eq 29 rfl) (nat_le_of_add_eq 197 rfl) (Eq.trans hp_eq rfl) hp)
| 8, hp_eq => False.elim (e3_not_prime_comp p 43 163 (nat_le_of_add_eq 41 rfl) (nat_le_of_add_eq 161 rfl) (Eq.trans hp_eq rfl) hp)
| 9, hp_eq => False.elim (e3_not_prime_comp p 47 167 (nat_le_of_add_eq 45 rfl) (nat_le_of_add_eq 165 rfl) (Eq.trans hp_eq rfl) hp)
| 10, hp_eq => by { rw [hp_eq]; exact e3_cert 8689 2173 6412482 339861546 (nat_le_of_add_eq 2172 rfl) (nat_le_of_add_eq 6412481 rfl) (nat_le_of_add_eq 339861545 rfl) rfl }
| 11, hp_eq => False.elim (e3_not_prime_comp p 13 733 (nat_le_of_add_eq 11 rfl) (nat_le_of_add_eq 731 rfl) (Eq.trans hp_eq rfl) hp)
| 12, hp_eq => False.elim (by { rw [hp_eq] at hle; exact nat_not_lt_of_le hle (nat_le_of_add_eq 0 rfl) })
| m' + 13, hp_eq => False.elim (by { rw [hp_eq] at hle; have hbig : 10369 <= 840 * (m' + 13) + 289 := by { rw [Nat.mul_add 840 m' 13]; exact nat_le_of_add_eq (840 * m' + 840) (by { have c : 10369 + (840 * m' + 840) = 840 * m' + (10369 + 840) := by { rw [<- Nat.add_assoc 10369 (840 * m') 840, Nat.add_comm 10369 (840 * m'), Nat.add_assoc] }; have c2 : 10369 + 840 = 840 * 13 + 289 := rfl; rw [c, c2, Nat.add_assoc (840 * m') (840 * 13) 289] }) }; exact nat_not_lt_of_le hle hbig })

private theorem e3_mordell_r361 (p : Nat) (hp : IsPrimeNat p) (hle : p <= 10368) :
    forall m : Nat, p = 840 * m + 361 -> ErdosStrausHolds p
| 0, hp_eq => False.elim (e3_not_prime_comp p 19 19 (nat_le_of_add_eq 17 rfl) (nat_le_of_add_eq 17 rfl) (Eq.trans hp_eq rfl) hp)
| 1, hp_eq => by { rw [hp_eq]; exact e3_cert 1201 306 21618 61251 (nat_le_of_add_eq 305 rfl) (nat_le_of_add_eq 21617 rfl) (nat_le_of_add_eq 61250 rfl) rfl }
| 2, hp_eq => False.elim (e3_not_prime_comp p 13 157 (nat_le_of_add_eq 11 rfl) (nat_le_of_add_eq 155 rfl) (Eq.trans hp_eq rfl) hp)
| 3, hp_eq => False.elim (e3_not_prime_comp p 43 67 (nat_le_of_add_eq 41 rfl) (nat_le_of_add_eq 65 rfl) (Eq.trans hp_eq rfl) hp)
| 4, hp_eq => False.elim (e3_not_prime_comp p 61 61 (nat_le_of_add_eq 59 rfl) (nat_le_of_add_eq 59 rfl) (Eq.trans hp_eq rfl) hp)
| 5, hp_eq => by { rw [hp_eq]; exact e3_cert 4561 1143 474344 542175192 (nat_le_of_add_eq 1142 rfl) (nat_le_of_add_eq 474343 rfl) (nat_le_of_add_eq 542175191 rfl) rfl }
| 6, hp_eq => False.elim (e3_not_prime_comp p 11 491 (nat_le_of_add_eq 9 rfl) (nat_le_of_add_eq 489 rfl) (Eq.trans hp_eq rfl) hp)
| 7, hp_eq => False.elim (e3_not_prime_comp p 79 79 (nat_le_of_add_eq 77 rfl) (nat_le_of_add_eq 77 rfl) (Eq.trans hp_eq rfl) hp)
| 8, hp_eq => False.elim (e3_not_prime_comp p 73 97 (nat_le_of_add_eq 71 rfl) (nat_le_of_add_eq 95 rfl) (Eq.trans hp_eq rfl) hp)
| 9, hp_eq => False.elim (e3_not_prime_comp p 89 89 (nat_le_of_add_eq 87 rfl) (nat_le_of_add_eq 87 rfl) (Eq.trans hp_eq rfl) hp)
| 10, hp_eq => by { rw [hp_eq]; exact e3_cert 8761 2193 1787244 76851492 (nat_le_of_add_eq 2192 rfl) (nat_le_of_add_eq 1787243 rfl) (nat_le_of_add_eq 76851491 rfl) rfl }
| 11, hp_eq => by { rw [hp_eq]; exact e3_cert 9601 2405 1248130 46180810 (nat_le_of_add_eq 2404 rfl) (nat_le_of_add_eq 1248129 rfl) (nat_le_of_add_eq 46180809 rfl) rfl }
| 12, hp_eq => False.elim (by { rw [hp_eq] at hle; exact nat_not_lt_of_le hle (nat_le_of_add_eq 72 rfl) })
| m' + 13, hp_eq => False.elim (by { rw [hp_eq] at hle; have hbig : 10369 <= 840 * (m' + 13) + 361 := by { rw [Nat.mul_add 840 m' 13]; exact nat_le_of_add_eq (840 * m' + 912) (by { have c : 10369 + (840 * m' + 912) = 840 * m' + (10369 + 912) := by { rw [<- Nat.add_assoc 10369 (840 * m') 912, Nat.add_comm 10369 (840 * m'), Nat.add_assoc] }; have c2 : 10369 + 912 = 840 * 13 + 361 := rfl; rw [c, c2, Nat.add_assoc (840 * m') (840 * 13) 361] }) }; exact nat_not_lt_of_le hle hbig })

private theorem e3_mordell_r529 (p : Nat) (hp : IsPrimeNat p) (hle : p <= 10368) :
    forall m : Nat, p = 840 * m + 529 -> ErdosStrausHolds p
| 0, hp_eq => False.elim (e3_not_prime_comp p 23 23 (nat_le_of_add_eq 21 rfl) (nat_le_of_add_eq 21 rfl) (Eq.trans hp_eq rfl) hp)
| 1, hp_eq => False.elim (e3_not_prime_comp p 37 37 (nat_le_of_add_eq 35 rfl) (nat_le_of_add_eq 35 rfl) (Eq.trans hp_eq rfl) hp)
| 2, hp_eq => False.elim (e3_not_prime_comp p 47 47 (nat_le_of_add_eq 45 rfl) (nat_le_of_add_eq 45 rfl) (Eq.trans hp_eq rfl) hp)
| 3, hp_eq => by { rw [hp_eq]; exact e3_cert 3049 765 219528 6219960 (nat_le_of_add_eq 764 rfl) (nat_le_of_add_eq 219527 rfl) (nat_le_of_add_eq 6219959 rfl) rfl }
| 4, hp_eq => by { rw [hp_eq]; exact e3_cert 3889 975 350010 22750650 (nat_le_of_add_eq 974 rfl) (nat_le_of_add_eq 350009 rfl) (nat_le_of_add_eq 22750649 rfl) rfl }
| 5, hp_eq => by { rw [hp_eq]; exact e3_cert 4729 1185 510732 201739140 (nat_le_of_add_eq 1184 rfl) (nat_le_of_add_eq 510731 rfl) (nat_le_of_add_eq 201739139 rfl) rfl }
| 6, hp_eq => by { rw [hp_eq]; exact e3_cert 5569 1394 1109029 506446965082 (nat_le_of_add_eq 1393 rfl) (nat_le_of_add_eq 1109028 rfl) (nat_le_of_add_eq 506446965081 rfl) rfl }
| 7, hp_eq => False.elim (e3_not_prime_comp p 13 493 (nat_le_of_add_eq 11 rfl) (nat_le_of_add_eq 491 rfl) (Eq.trans hp_eq rfl) hp)
| 8, hp_eq => False.elim (e3_not_prime_comp p 11 659 (nat_le_of_add_eq 9 rfl) (nat_le_of_add_eq 657 rfl) (Eq.trans hp_eq rfl) hp)
| 9, hp_eq => by { rw [hp_eq]; exact e3_cert 8089 2023 5500520 654561880 (nat_le_of_add_eq 2022 rfl) (nat_le_of_add_eq 5500519 rfl) (nat_le_of_add_eq 654561879 rfl) rfl }
| 10, hp_eq => by { rw [hp_eq]; exact e3_cert 8929 2233 6678892 1355815076 (nat_le_of_add_eq 2232 rfl) (nat_le_of_add_eq 6678891 rfl) (nat_le_of_add_eq 1355815075 rfl) rfl }
| 11, hp_eq => by { rw [hp_eq]; exact e3_cert 9769 2444 3428919 644636772 (nat_le_of_add_eq 2443 rfl) (nat_le_of_add_eq 3428918 rfl) (nat_le_of_add_eq 644636771 rfl) rfl }
| 12, hp_eq => False.elim (by { rw [hp_eq] at hle; exact nat_not_lt_of_le hle (nat_le_of_add_eq 240 rfl) })
| m' + 13, hp_eq => False.elim (by { rw [hp_eq] at hle; have hbig : 10369 <= 840 * (m' + 13) + 529 := by { rw [Nat.mul_add 840 m' 13]; exact nat_le_of_add_eq (840 * m' + 1080) (by { have c : 10369 + (840 * m' + 1080) = 840 * m' + (10369 + 1080) := by { rw [<- Nat.add_assoc 10369 (840 * m') 1080, Nat.add_comm 10369 (840 * m'), Nat.add_assoc] }; have c2 : 10369 + 1080 = 840 * 13 + 529 := rfl; rw [c, c2, Nat.add_assoc (840 * m') (840 * 13) 529] }) }; exact nat_not_lt_of_le hle hbig })

-- ESC-13: Unconditional Proof of Erdos-Straus for All 10,367 Integers 2 <= n <= 10,368
theorem erdos_straus_unconditional_all_n_le_10368 (n : Nat) (hn2 : 2 <= n) (hn_hi : n <= 10368) :
    ErdosStrausHolds n :=
  Exists.elim (exists_prime_divisor_of_ge2 n hn2) (fun p hp =>
    Exists.elim hp.2 (fun k hk => by {
      have hk1 : 1 <= k := by {
        cases k with
        | zero => rw [Nat.mul_zero] at hk; rw [hk] at hn2; exact False.elim (nat_not_lt_of_le hn2 (nat_le_of_add_eq 1 rfl))
        | succ k' => exact e3_pos_add1 k' };
      have hp_le_n : p <= n := by {
        have m := Nat.mul_le_mul_left p hk1; rw [Nat.mul_one, <- hk] at m; exact m };
      have hp_hi : p <= 10368 := nat_le_trans hp_le_n hn_hi;
      have hp_esc : ErdosStrausHolds p :=
        Or.elim (clpd_mod840_complete_dichotomy p hp.1.1)
          (fun h => h)
          (fun hm => Exists.elim hm (fun m h6 =>
            Or.elim h6 (fun e => e3_mordell_r1 p hp.1 hp_hi m e)
              (fun h5 => Or.elim h5 (fun e => e3_mordell_r121 p hp.1 hp_hi m e)
                (fun h4 => Or.elim h4 (fun e => e3_mordell_r169 p hp.1 hp_hi m e)
                  (fun h3 => Or.elim h3 (fun e => e3_mordell_r289 p hp.1 hp_hi m e)
                    (fun h2 => Or.elim h2 (fun e => e3_mordell_r361 p hp.1 hp_hi m e)
                      (fun e => e3_mordell_r529 p hp.1 hp_hi m e)))))));
      rw [hk]; exact esc_mul_scale p k hk1 hp_esc }))

-- =============================================================================

-- STAGE 4: Fermat Little Theorem & Quadratic-Residue Covering Obstruction

-- =============================================================================

-- BEGIN E4 BODY
def binom : Nat -> Nat -> Nat | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 1 | n + 1, k + 1 => binom n k + binom n (k + 1)
private theorem e4_bz0 : forall n : Nat, binom n 0 = 1 | 0 => rfl | _ + 1 => rfl
private theorem le1s (x : Nat) : 1 <= x + 1 := nat_le_of_add_eq x (Nat.add_comm 1 x)
private theorem csuc {a b : Nat} (h : a + 1 = b + 1) : a = b :=
(nat_add_left_cancel 1 a b (by { rw [Nat.add_comm 1 a, Nat.add_comm 1 b, h] }))
private theorem na3r (a b c : Nat) : (a + b) + c = (a + c) + b := by {
rw [Nat.add_assoc a b c, Nat.add_comm b c, <- Nat.add_assoc a c b] }
private theorem na4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by {
rw [Nat.add_assoc a b (c + d), <- Nat.add_assoc b c d, Nat.add_comm b c,
Nat.add_assoc c b d, <- Nat.add_assoc a c (b + d)] }
private theorem nm4 (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by {
rw [Nat.mul_assoc a b (c * d), <- Nat.mul_assoc b c d, Nat.mul_comm b c,
Nat.mul_assoc c b d, <- Nat.mul_assoc a c (b * d)] }
private theorem bgz : forall (n k : Nat), n < k -> binom n k = 0
| 0, 0, h => False.elim (nat_not_lt_of_le (Nat.le_refl 0) h) | 0, _ + 1, _ => rfl
| n + 1, 0, h => False.elim (nat_not_lt_of_le (Nat.zero_le (n + 1)) h) | n + 1, k + 1, h => by {
have hnk : n < k := (Exists.elim (nat_exists_add_of_le h) (fun d hd =>
nat_le_of_add_eq d (csuc (by {
have hd0 : ((n + 1) + 1) + d = k + 1 := hd; rw [<- na3r (n + 1) 1 d, hd0] }))));
have hb : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl;
rw [hb, bgz n k hnk, bgz n (k + 1) (nat_le_trans hnk (nat_le_of_add_eq 1 rfl))] }
private theorem bdg : forall n : Nat, binom n n = 1 | 0 => rfl | n + 1 => by {
have hb : binom (n + 1) (n + 1) = binom n n + binom n (n + 1) := rfl;
rw [hb, bdg n, bgz n (n + 1) (Nat.le_refl (n + 1))] }
private theorem bab_z (n' : Nat) (ih : 1 * binom (n' + 1) 1 = (n' + 1) * binom n' 0) :
1 * binom (n' + 1 + 1) 1 = (n' + 1 + 1) * binom (n' + 1) 0 := by {
rw [Nat.one_mul, e4_bz0 n', Nat.mul_one] at ih;
have hb : binom (n' + 1 + 1) 1 = binom (n' + 1) 0 + binom (n' + 1) 1 := rfl;
rw [Nat.one_mul, hb, e4_bz0 (n' + 1), Nat.mul_one, ih, Nat.add_comm 1 (n' + 1)] }
private theorem bab_s (n' k' : Nat)
(ih1 : (k' + 1) * binom (n' + 1) (k' + 1) = (n' + 1) * binom n' k')
(ih2 : (k' + 1 + 1) * binom (n' + 1) (k' + 1 + 1) = (n' + 1) * binom n' (k' + 1)) :
(k' + 1 + 1) * binom (n' + 1 + 1) (k' + 1 + 1) = (n' + 1 + 1) * binom (n' + 1) (k' + 1) := by {
have hb1 : binom (n' + 1 + 1) (k' + 1 + 1) = binom (n' + 1) (k' + 1) + binom (n' + 1) (k' + 1 + 1) := rfl;
have hb2 : binom (n' + 1) (k' + 1) = binom n' k' + binom n' (k' + 1) := rfl;
rw [hb1, Nat.mul_add (k' + 1 + 1) _ _, ih2, Nat.add_mul (k' + 1) 1 _, Nat.one_mul, ih1,
na3r ((n' + 1) * binom n' k') _ _, <- Nat.mul_add (n' + 1), hb2, Nat.add_mul (n' + 1) 1 _, Nat.one_mul] }
private theorem bab : forall (n k : Nat), (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k
| 0, 0 => rfl | 0, _ + 1 => rfl | n' + 1, 0 => bab_z n' (bab n' 0)
| n' + 1, k' + 1 => bab_s n' k' (bab n' k') (bab n' (k' + 1))
private theorem ndvd_lt_s {q k' c' : Nat} (hc : k' + 1 = q * (c' + 1)) (hlt : k' + 1 < q) : False := by {
have m := Nat.mul_le_mul_left q (le1s c'); rw [Nat.mul_one, <- hc] at m; exact nat_not_lt_of_le m hlt }
private theorem ndvd_lt {q k' : Nat} (hd : NatDvd q (k' + 1)) (hlt : k' + 1 < q) : False :=
(Exists.elim hd (fun c hc => by { cases c with | zero => rw [Nat.mul_zero] at hc; cases hc | succ c' => exact ndvd_lt_s hc hlt }))
private theorem pdib_ss (q' k' : Nat) (hq : IsPrimeNat (q' + 1)) (hk_lt : k' + 1 < q' + 1) :
NatDvd (q' + 1) (binom (q' + 1) (k' + 1)) :=
(Or.elim (prime_dvd_mul hq (Exists.intro (binom q' k') (bab q' k')))
(fun hdk => False.elim (ndvd_lt hdk hk_lt)) (fun hdb => hdb))
private theorem pdib_s (q' k : Nat) (hq : IsPrimeNat (q' + 1)) (hk1 : 1 <= k) (hk_lt : k < q' + 1) :
NatDvd (q' + 1) (binom (q' + 1) k) := by {
cases k with | zero => exact False.elim (nat_not_lt_of_le hk1 (Nat.le_refl 1)) | succ k' => exact pdib_ss q' k' hq hk_lt }
theorem prime_dvd_interior_binom (q k : Nat) (hq : IsPrimeNat q) (hk1 : 1 <= k) (hk_lt : k < q) :
NatDvd q (binom q k) := by {
cases q with | zero => exact False.elim (nat_not_lt_of_le hq.1 (nat_le_of_add_eq 1 rfl)) | succ q' => exact pdib_s q' k hq hk1 hk_lt }
def natSumRange (f : Nat -> Nat) : Nat -> Nat | 0 => 0 | m + 1 => natSumRange f m + f m
private theorem ssb (x n : Nat) : forall m : Nat, m <= n ->
natSumRange (fun k : Nat => binom n k * x ^ (k + 1)) m +
natSumRange (fun k : Nat => binom n (k + 1) * x ^ (k + 1)) m =
natSumRange (fun k : Nat => binom (n + 1) (k + 1) * x ^ (k + 1)) m
| 0, _ => rfl | m + 1, hmn => by {
dsimp only [natSumRange];
have ih := ssb x n m (nat_le_trans (nat_le_of_add_eq 1 rfl) hmn);
have hb : binom (n + 1) (m + 1) = binom n m + binom n (m + 1) := rfl;
rw [hb, Nat.add_mul (binom n m) (binom n (m + 1)) (x ^ (m + 1)), <- ih, na4] }
private theorem nms (c : Nat) (f : Nat -> Nat) :
forall m : Nat, natSumRange f m * c = natSumRange (fun k : Nat => f k * c) m
| 0 => Nat.zero_mul c | m + 1 => by { dsimp only [natSumRange]; rw [Nat.add_mul, nms c f m] }
private theorem bss_0 (x n : Nat) :
x + natSumRange (fun k : Nat => (binom n (k + 1) * x ^ (k + 1)) * x) 0 =
natSumRange (fun k : Nat => binom n k * x ^ (k + 1)) 1 := by {
dsimp only [natSumRange]; have p0 : x ^ 0 = 1 := rfl;
rw [Nat.add_zero, Nat.zero_add, e4_bz0 n, Nat.one_mul, Nat.pow_succ x 0, p0, Nat.one_mul] }
private theorem bss (x n : Nat) : forall m : Nat,
x + natSumRange (fun k : Nat => (binom n (k + 1) * x ^ (k + 1)) * x) m =
natSumRange (fun k : Nat => binom n k * x ^ (k + 1)) (m + 1)
| 0 => bss_0 x n | m + 1 => by {
have hl : natSumRange (fun k : Nat => (binom n (k + 1) * x ^ (k + 1)) * x) (m + 1) =
(natSumRange (fun k : Nat => (binom n (k + 1) * x ^ (k + 1)) * x) m +
(binom n (m + 1) * x ^ (m + 1)) * x) := rfl;
have hr : natSumRange (fun k : Nat => binom n k * x ^ (k + 1)) (m + 1 + 1) =
(natSumRange (fun k : Nat => binom n k * x ^ (k + 1)) (m + 1) +
binom n (m + 1) * x ^ (m + 1 + 1)) := rfl;
rw [hl, hr, <- Nat.add_assoc x _ _, bss x n m,
Nat.mul_assoc (binom n (m + 1)) (x ^ (m + 1)) x, <- Nat.pow_succ x (m + 1)] }
private theorem bes (x : Nat) :
forall n : Nat, (x + 1) ^ n = 1 + natSumRange (fun k : Nat => binom n (k + 1) * x ^ (k + 1)) n
| 0 => rfl | n + 1 => by {
rw [Nat.pow_succ (x + 1) n, bes x n,
Nat.mul_add (1 + natSumRange (fun k => binom n (k + 1) * x ^ (k + 1)) n) x 1,
Nat.mul_one, Nat.add_mul 1 _ x, Nat.one_mul, nms x _ n, bss x n n];
dsimp only [natSumRange]; rw [bdg n, Nat.one_mul, bdg (n + 1), Nat.one_mul];
let S1 := natSumRange (fun k => binom n k * x ^ (k + 1)) n;
let S2 := natSumRange (fun k => binom n (k + 1) * x ^ (k + 1)) n;
rw [<- ssb x n n (Nat.le_refl n), Nat.add_comm 1 S2, <- Nat.add_assoc (S1 + x ^ (n + 1)) S2 1,
Nat.add_comm (S1 + x ^ (n + 1) + S2) 1, na3r S1 (x ^ (n + 1)) S2] }
private theorem dsr (q : Nat) (f : Nat -> Nat) :
forall m : Nat, (forall k : Nat, k < m -> NatDvd q (f k)) -> NatDvd q (natSumRange f m)
| 0, _ => Exists.intro 0 (Eq.symm (Nat.mul_zero q)) | m + 1, hd =>
(Exists.elim (dsr q f m (fun k hk => hd k (nat_le_trans hk (nat_le_of_add_eq 1 rfl)))) (fun c1 hc1 =>
Exists.elim (hd m (Nat.le_refl (m + 1))) (fun c2 hc2 =>
Exists.intro (c1 + c2) (by { dsimp only [natSumRange]; rw [hc1, hc2, <- Nat.mul_add q c1 c2] }))))
private theorem fd_succ (q' x : Nat) (hq : IsPrimeNat (q' + 1)) :
Exists (fun c : Nat => (x + 1) ^ (q' + 1) = (x ^ (q' + 1) + 1) + (q' + 1) * c) := by {
have hexp := bes x (q' + 1); dsimp only [natSumRange] at hexp;
rw [bdg (q' + 1), Nat.one_mul] at hexp;
exact (Exists.elim (dsr (q' + 1) (fun k : Nat => binom (q' + 1) (k + 1) * x ^ (k + 1)) q' (fun k hk =>
Exists.elim (prime_dvd_interior_binom (q' + 1) (k + 1) hq (le1s k) (nat_add_le_add hk (Nat.le_refl 1)))
(fun cb hcb => Exists.intro (cb * x ^ (k + 1)) (by { rw [hcb, Nat.mul_assoc (q' + 1) cb _] }))))
(fun c hc => Exists.intro c (by {
rw [hexp, hc, Nat.add_comm ((q' + 1) * c) _, <- Nat.add_assoc 1 (x ^ (q' + 1)) _,
Nat.add_comm 1 (x ^ (q' + 1))] }))) }
theorem freshman_dream_succ_prime (q x : Nat) (hq : IsPrimeNat q) :
Exists (fun c : Nat => (x + 1) ^ q = (x ^ q + 1) + q * c) := by {
cases q with | zero => exact False.elim (nat_not_lt_of_le hq.1 (nat_le_of_add_eq 1 rfl)) | succ q' => exact fd_succ q' x hq }
private theorem flp_0 (q : Nat) (hq : IsPrimeNat q) : 0 ^ q = 0 + q * 0 := by {
cases q with | zero => exact False.elim (nat_not_lt_of_le hq.1 (nat_le_of_add_eq 1 rfl)) | succ _ => exact rfl }
theorem fermat_little_pow_sub (q : Nat) (hq : IsPrimeNat q) :
forall a : Nat, Exists (fun c : Nat => a ^ q = a + q * c)
| 0 => Exists.intro 0 (flp_0 q hq) | a + 1 => (Exists.elim (fermat_little_pow_sub q hq a) (fun c1 hc1 =>
Exists.elim (freshman_dream_succ_prime q a hq) (fun c2 hc2 => Exists.intro (c1 + c2) (by {
rw [hc2, hc1, na3r a (q * c1) 1, Nat.add_assoc (a + 1) (q * c1) (q * c2), <- Nat.mul_add q c1 c2] }))))
theorem fermat_little_theorem_prime (q a : Nat) (hq : IsPrimeNat q) (hnd : Not (NatDvd q a)) :
Exists (fun k : Nat => a ^ (q - 1) = 1 + q * k) := by {
have ha : 1 <= a := by { cases a with | zero => exact False.elim (hnd (Exists.intro 0 (Eq.symm (Nat.mul_zero q)))) | succ a' => exact le1s a' };
have hqe : (q - 1) + 1 = q := nat_sub_add_cancel (nat_le_trans (nat_le_of_add_eq 1 rfl) hq.1);
exact (Exists.elim (nat_exists_add_of_le (nat_pow_pos a ha (q - 1))) (fun d hd =>
Exists.elim (fermat_little_pow_sub q hq a) (fun c hc => by {
have hp : a ^ q = a * a ^ (q - 1) :=
(Eq.trans (congrArg (fun e : Nat => a ^ e) (Eq.symm hqe))
(Eq.trans (Nat.pow_succ a (q - 1)) (Nat.mul_comm (a ^ (q - 1)) a)));
rw [hp, <- hd, Nat.mul_add a 1 d, Nat.mul_one] at hc;
exact (Or.elim (prime_dvd_mul hq (Exists.intro c (nat_add_left_cancel a (a * d) (q * c) hc)))
(fun hda => False.elim (hnd hda)) (fun hdd => Exists.elim hdd (fun k hk => Exists.intro k (by { rw [<- hd, hk] })))) }))) }
private theorem ia4 (w x y z : Int) : (w + x) + (y + z) = (w + y) + (x + z) := by {
rw [Int.add_assoc w x (y + z), <- Int.add_assoc x y z, Int.add_comm x y,
Int.add_assoc y x z, <- Int.add_assoc w y (x + z)] }
private theorem ia3r (a b c : Int) : (a + b) + c = (a + c) + b := by {
rw [Int.add_assoc a b c, Int.add_comm b c, <- Int.add_assoc a c b] }
private theorem im4 (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by {
rw [Int.mul_assoc a b (c * d), <- Int.mul_assoc b c d, Int.mul_comm b c,
Int.mul_assoc c b d, <- Int.mul_assoc a c (b * d)] }
private theorem isb (a b c : Int) : a * (b - c) = a * b - a * c := by {
rw [@Int.sub_eq_add_neg b c, Int.mul_add a b (- c), Int.mul_neg a c, <- @Int.sub_eq_add_neg (a * b) (a * c)] }
private theorem ias (x : Int) : x + x = 2 * x := by { have e : (2 : Int) = 1 + 1 := rfl; rw [e, Int.add_mul 1 1 x, Int.one_mul] }
private theorem ids (U V : Int) : (U - V) * (U + V) = U * U - V * V := by {
rw [@Int.sub_eq_add_neg U V, Int.add_mul U (- V) (U + V), Int.mul_add U U V, Int.mul_add (- V) U V,
Int.neg_mul V U, Int.neg_mul V V, Int.mul_comm V U, Int.add_comm (- (U * V)) (- (V * V)),
ia4 (U * U) (U * V) (- (V * V)) (- (U * V)), int_add_right_neg (U * V), Int.add_zero,
<- @Int.sub_eq_add_neg (U * U) (V * V)] }
private theorem op_alg (a b k u v : Int) (hk : u + v = (a + b) * k) :
u * (a * a) + v * (b * b) = (a + b) * (a * a * k - v * (a - b)) := by {
have hd : (a + b) * (a - b) = a * a - b * b := by { rw [Int.mul_comm (a + b) (a - b), ids a b] };
have hl : (a + b) * (a * a * k - v * (a - b)) = (a * a) * ((a + b) * k) - v * ((a + b) * (a - b)) := by {
rw [isb (a + b), <- Int.mul_assoc (a + b) (a * a) k, Int.mul_comm (a + b) (a * a),
Int.mul_assoc (a * a) (a + b) k, <- Int.mul_assoc (a + b) v (a - b),
Int.mul_comm (a + b) v, Int.mul_assoc v (a + b) (a - b)] };
rw [hl, <- hk, hd, Int.mul_add (a * a) u v, isb v (a * a) (b * b),
@Int.sub_eq_add_neg ((a * a) * u + (a * a) * v) _, @Int.sub_eq_add_neg (v * (a * a)) (v * (b * b)),
int_neg_add (v * (a * a)) _, Int.neg_neg, Int.mul_comm (a * a) u, Int.mul_comm (a * a) v,
Int.add_assoc (u * (a * a)) (v * (a * a)) _, <- Int.add_assoc (v * (a * a)) (- (v * (a * a))) _,
int_add_right_neg, Int.zero_add] }
private theorem ops_0 (A B : Nat) :
IntDvd ((A : Int) + (B : Int)) (((A ^ (2 * 0 + 1) : Nat) : Int) + ((B ^ (2 * 0 + 1) : Nat) : Int)) :=
(Exists.intro 1 (by {
have h1 : 2 * 0 + 1 = 1 := rfl;
have pa : A ^ 0 = 1 := rfl; have pb : B ^ 0 = 1 := rfl;
rw [h1, Nat.pow_succ A 0, Nat.pow_succ B 0, pa, pb, Nat.one_mul A, Nat.one_mul B, Int.mul_one] }))
private theorem np2 (Z e : Nat) : Z ^ (e + 2) = Z ^ e * (Z * Z) := by {
have s1 : e + 2 = (e + 1) + 1 := rfl;
rw [s1, Nat.pow_succ Z (e + 1), Nat.pow_succ Z e, Nat.mul_assoc] }
private theorem ops (A B : Nat) :
forall m : Nat, IntDvd ((A : Int) + (B : Int)) (((A ^ (2 * m + 1) : Nat) : Int) + ((B ^ (2 * m + 1) : Nat) : Int))
| 0 => ops_0 A B | m + 1 => (Exists.elim (ops A B m) (fun k hk =>
Exists.intro ((A : Int) * (A : Int) * k - ((B ^ (2 * m + 1) : Nat) : Int) * ((A : Int) - (B : Int))) (by {
have hexp : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by { rw [Nat.mul_add 2 m 1] };
rw [hexp, np2 A (2 * m + 1), np2 B (2 * m + 1),
Int.natCast_mul (A ^ (2 * m + 1)) (A * A), Int.natCast_mul (B ^ (2 * m + 1)) (B * B),
Int.natCast_mul A A, Int.natCast_mul B B];
exact op_alg (A : Int) (B : Int) k ((A ^ (2 * m + 1) : Nat) : Int) ((B ^ (2 * m + 1) : Nat) : Int) hk })))
private theorem ddr {q A B : Nat} (hq1 : 1 <= q) (hab : NatDvd q (A + B)) (hb : NatDvd q B) : NatDvd q A :=
(Exists.elim hab (fun ks hks => Exists.elim hb (fun kb hkb => Or.elim (nat_trichotomy ks kb)
(fun hlt => False.elim (by {
have hm1 : q * (ks + 1) <= q * kb := Nat.mul_le_mul_left q hlt;
rw [Nat.mul_add q ks 1, Nat.mul_one, <- hkb] at hm1;
have hm2 : B <= A + B := nat_le_of_add_eq A (Nat.add_comm B A); rw [hks] at hm2;
exact nat_not_lt_of_le (Nat.le_refl _) (nat_le_trans (nat_add_le_add (Nat.le_refl _) hq1) (nat_le_trans hm1 hm2)) }))
(fun hrest => Exists.elim (nat_exists_add_of_le (Or.elim hrest (fun he => by { rw [he]; exact Nat.le_refl _ })
(fun hgt => nat_le_trans (nat_le_of_add_eq 1 rfl) hgt))) (fun d hd => Exists.intro d (by {
rw [<- hd, Nat.mul_add q kb d, hkb, Nat.add_comm A (q * kb)] at hks;
exact nat_add_left_cancel (q * kb) A (q * d) hks }))))))
private theorem sp2 (Z : Nat) : forall e : Nat, (Z * Z) ^ e = Z ^ (2 * e) | 0 => rfl | e + 1 => by {
have s1 : 2 * e + 2 = (2 * e + 1) + 1 := rfl;
rw [Nat.pow_succ (Z * Z) e, sp2 Z e, Nat.mul_add 2 e 1, Nat.mul_one, s1,
Nat.pow_succ Z (2 * e + 1), Nat.pow_succ Z (2 * e), Nat.mul_assoc (Z ^ (2 * e)) Z Z] }
private theorem dem (q X : Nat) (hq1 : 1 <= q) : Or (NatDvd q X) (Not (NatDvd q X)) :=
(Or.elim (dec_em (X % q = 0))
(fun hm0 => Or.inl (Exists.intro (X / q) (by {
have hd := Nat.div_add_mod X q; rw [hm0, Nat.add_zero] at hd; exact Eq.symm hd })))
(fun hnz => Or.inr (fun hdx => Exists.elim hdx (fun k hk => by {
have hm := nat_mul_mod_self_left q k hq1; rw [<- hk] at hm; exact hnz hm }))))
private theorem ssl (q m X Y : Nat) (hq : IsPrimeNat q) (hq4 : q = 4 * m + 3)
(hdvd : NatDvd q (X * X + Y * Y)) : NatDvd q X := by {
have hq1 : 1 <= q := nat_le_trans (nat_le_of_add_eq 1 rfl) hq.1;
exact (Or.elim (dem q X hq1) (fun hx => hx) (fun hnx => False.elim (by {
have hny : Not (NatDvd q Y) := (fun hy => Exists.elim hy (fun ky hky =>
Or.elim (prime_dvd_mul hq (ddr hq1 hdvd (Exists.intro (ky * Y) (by { rw [hky, Nat.mul_assoc q ky (q * ky)] }))))
(fun h => hnx h) (fun h => hnx h)));
exact (Exists.elim (fermat_little_theorem_prime q X hq hnx) (fun kx hkx =>
Exists.elim (fermat_little_theorem_prime q Y hq hny) (fun ky hky =>
Exists.elim hdvd (fun ks hks =>
Exists.elim (ops (X * X) (Y * Y) m) (fun ki hki => by {
have hqm1 : q - 1 = 2 * (2 * m + 1) := csuc (by {
have c4 : 2 * 2 = 4 := rfl;
rw [nat_sub_add_cancel hq1, hq4, Nat.mul_add 2 (2 * m) 1, <- Nat.mul_assoc 2 2 m,
c4, Nat.mul_one, Nat.add_assoc (4 * m) 2 1] });
rw [hqm1, <- sp2 X (2 * m + 1)] at hkx; rw [hqm1, <- sp2 Y (2 * m + 1)] at hky;
rw [<- Int.natCast_add ((X * X) ^ (2 * m + 1)) _, <- Int.natCast_add (X * X) (Y * Y),
hkx, hky, hks, na4 1 (q * kx) 1 (q * ky), <- Nat.mul_add q kx ky,
Int.natCast_add 2 _, Int.natCast_mul q (kx + ky), Int.natCast_mul q ks,
Int.mul_assoc (q : Int) (ks : Int) ki] at hki;
have h2c : ((2 : Nat) : Int) = (2 : Int) := rfl; rw [h2c] at hki;
have hcong : IntCongMod (q : Int) 2 0 := (Exists.intro ((ks : Int) * ki - ((kx + ky : Nat) : Int)) (by {
have sub0 : (2 : Int) - 0 = 2 := by {
rw [@Int.sub_eq_add_neg 2 0]; have hz : - (0 : Int) = 0 := rfl; rw [hz, Int.add_zero] };
rw [sub0, isb (q : Int), <- hki, int_add_sub_cancel] }));
have h2ltq : 2 < q := by { rw [hq4]; exact nat_le_of_add_eq (4 * m) (Nat.add_comm 3 (4 * m)) };
have h20 : (2 : Int) = 0 := ((euclidMod_spec_and_unique 0 q hq1).2.2.2 2 0
(int_nonneg_natCast 2) (nat_lt_imp_int_lt h2ltq) (int_nonneg_natCast 0) (nat_lt_imp_int_lt hq1) hcong);
cases h20 }))))) }))) }
theorem prime_mod4_eq_3_sum_squares_obstruction (q m X Y : Nat) (hq : IsPrimeNat q)
(hq4 : q = 4 * m + 3) (hdvd : NatDvd q (X * X + Y * Y)) : And (NatDvd q X) (NatDvd q Y) :=
(And.intro (ssl q m X Y hq hq4 hdvd) (ssl q m Y X hq hq4 (by { rw [Nat.add_comm (Y * Y) (X * X)]; exact hdvd })))
private theorem lt04 : 0 < 4 := nat_le_of_add_eq 3 rfl
private theorem eno_0 (Y : Nat) (h : 2 * 0 = 2 * Y + 1) : False := by { rw [Nat.mul_zero] at h; cases h }
private theorem eno_s0 (X : Nat) (h : 2 * (X + 1) = 2 * 0 + 1) : False := by {
have h1 : (2 * X + 1) + 1 = 0 + 1 := by { rw [Nat.mul_add 2 X 1] at h; exact h };
cases (csuc h1) }
private theorem eno : forall (X Y : Nat), 2 * X = 2 * Y + 1 -> False
| 0, Y, h => eno_0 Y h | X + 1, 0, h => eno_s0 X h
| X + 1, Y + 1, h => (eno X Y (by {
have hc : 2 * (X + 1) = 2 * (Y + 1) + 1 := h;
rw [Nat.mul_add 2 X 1, Nat.mul_add 2 Y 1, Nat.mul_one, Nat.add_comm (2 * X) 2,
Nat.add_comm (2 * Y) 2, Nat.add_assoc 2 (2 * Y) 1] at hc;
exact nat_add_left_cancel 2 (2 * X) (2 * Y + 1) hc }))
private theorem m4u_00 {r1 r2 : Nat} (h : 4 * 0 + r1 = 4 * 0 + r2) : r1 = r2 := by {
rw [Nat.mul_zero, Nat.zero_add r1, Nat.zero_add r2] at h; exact h }
private theorem m4u_0s (B r1 r2 : Nat) (hr1 : r1 < 4) (h : 4 * 0 + r1 = 4 * (B + 1) + r2) : False := by {
rw [Nat.mul_zero, Nat.zero_add, Nat.mul_add 4 B 1, Nat.mul_one, Nat.add_assoc (4 * B) 4 r2,
Nat.add_comm (4 * B) (4 + r2), Nat.add_assoc 4 r2 (4 * B)] at h;
exact nat_not_lt_of_le (nat_le_of_add_eq (r2 + 4 * B) (Eq.symm h)) hr1 }
private theorem m4u : forall (A B r1 r2 : Nat), r1 < 4 -> r2 < 4 -> 4 * A + r1 = 4 * B + r2 -> r1 = r2
| 0, 0, _, _, _, _, h => m4u_00 h
| 0, B + 1, r1, r2, hr1, _, h => False.elim (m4u_0s B r1 r2 hr1 h)
| A + 1, 0, r1, r2, _, hr2, h => False.elim (m4u_0s A r2 r1 hr2 (Eq.symm h))
| A + 1, B + 1, r1, r2, hr1, hr2, h => (m4u A B r1 r2 hr1 hr2 (by {
have hc : 4 * (A + 1) + r1 = 4 * (B + 1) + r2 := h;
rw [Nat.mul_add 4 A 1, Nat.mul_add 4 B 1, Nat.mul_one, Nat.add_comm (4 * A) 4,
Nat.add_comm (4 * B) 4, Nat.add_assoc 4 (4 * A) r1, Nat.add_assoc 4 (4 * B) r2] at hc;
exact nat_add_left_cancel 4 (4 * A + r1) (4 * B + r2) hc }))
private theorem mod4_cases {P : Prop} {q x : Nat} (hd : 4 * q + x % 4 = x)
(h0 : 4 * q + 0 = x -> P) (h1 : 4 * q + 1 = x -> P) (h2 : 4 * q + 2 = x -> P) (h3 : 4 * q + 3 = x -> P) : P := by {
have go : forall r : Nat, 4 * q + r = x -> r < 4 -> P :=
(fun r => match r with | 0 => fun h _ => h0 h | 1 => fun h _ => h1 h | 2 => fun h _ => h2 h | 3 => fun h _ => h3 h | r' + 4 => fun _ hlt => False.elim (nat_not_lt_of_le (nat_le_of_add_eq r' (Nat.add_comm 4 r')) hlt));
exact go (x % 4) hd (Nat.mod_lt x lt04) }
private theorem m4f_a0 (kp M N kN p : Nat) (hM : N = p * M) (hN : N = 4 * kN + 3) (hp0 : 4 * kp + 0 = p) : False := by {
have hp0' : 4 * kp = p := hp0;
have h03 : 0 = 3 := (m4u (kp * M) kN 0 3 lt04 (nat_le_of_add_eq 0 rfl)
(by { have hz : 4 * (kp * M) + 0 = 4 * (kp * M) := rfl; rw [hz, <- Nat.mul_assoc 4 kp M, hp0', <- hM, hN] }));
cases h03 }
private theorem m4f_a1 (fl N kN p M kp : Nat) (hle : N <= fl + 1) (hN : N = 4 * kN + 3)
(hp2 : 2 <= p) (hM : N = p * M) (hp1 : 4 * kp + 1 = p) :
And (M <= fl) (M = 4 * (M / 4) + 3) := by {
let kM := M / 4; have hdM : 4 * kM + M % 4 = M := Nat.div_add_mod M 4;
have hao : (4 * kp + 1) * M = 4 * kp * M + M := by { rw [Nat.add_mul (4 * kp) 1 M, Nat.one_mul] };
have hr3 : M % 4 = 3 := (m4u (kp * M + kM) kN (M % 4) 3 (Nat.mod_lt M lt04) (nat_le_of_add_eq 0 rfl) (by {
rw [Nat.mul_add 4 (kp * M) kM, <- Nat.mul_assoc 4 kp M, Nat.add_assoc (4 * kp * M) (4 * kM) (M % 4),
hdM, <- hao, hp1, <- hM, hN] }));
have hM3 : M = 4 * kM + 3 := Eq.trans (Eq.symm hdM) (congrArg (fun r : Nat => 4 * kM + r) hr3);
have hMp : 1 <= M := by { rw [hM3]; exact nat_le_of_add_eq (4 * kM + 2) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (4 * kM) 2 1] }) };
have hMN : M + 1 <= N := by {
have hm2 : M * 2 <= p * M := by { rw [Nat.mul_comm M 2]; exact Nat.mul_le_mul_right M hp2 };
have s2 : M * 2 = M + M := by { have t : 2 = 1 + 1 := rfl; rw [t, Nat.mul_add, Nat.mul_one] };
rw [s2, <- hM] at hm2; exact nat_le_trans (nat_add_le_add (Nat.le_refl M) hMp) hm2 };
exact (And.intro (Exists.elim (nat_exists_add_of_le (nat_le_trans hMN hle))
(fun c hc => nat_le_of_add_eq c (csuc (by { rw [<- na3r M 1 c, hc] })))) hM3) }
private theorem m4f_lift {M N p : Nat} (hM : N = p * M)
(hex : Exists (fun q : Nat => Exists (fun m : Nat => And (IsPrimeNat q) (And (NatDvd q M) (q = 4 * m + 3))))) :
Exists (fun q : Nat => Exists (fun m : Nat => And (IsPrimeNat q) (And (NatDvd q N) (q = 4 * m + 3)))) :=
(Exists.elim hex (fun q hq_ex => Exists.elim hq_ex (fun m hm_ex => Exists.elim hm_ex.2.1 (fun cM hcM =>
Exists.intro q (Exists.intro m (And.intro hm_ex.1 (And.intro (Exists.intro (p * cM) (by {
rw [hM, hcM, <- Nat.mul_assoc p q cM, Nat.mul_comm p q, Nat.mul_assoc q p cM] })) hm_ex.2.2)))))))
private theorem m4f_a2 (kp M N kN p : Nat) (hM : N = p * M) (hN : N = 4 * kN + 3) (hp2 : 4 * kp + 2 = p) : False := by {
have c4 : 2 * 2 = 4 := rfl;
exact (eno ((2 * kp + 1) * M) (2 * kN + 1) (by {
rw [<- Nat.mul_assoc 2 (2 * kp + 1) M, Nat.mul_add 2 (2 * kp) 1, <- Nat.mul_assoc 2 2 kp,
c4, Nat.mul_one, hp2, <- hM, hN, Nat.mul_add 2 (2 * kN) 1, <- Nat.mul_assoc 2 2 kN,
c4, Nat.mul_one, Nat.add_assoc (4 * kN) 2 1] })) }
private theorem m4f (fuel : Nat) : forall (N kN : Nat), N <= fuel -> N = 4 * kN + 3 ->
Exists (fun q : Nat => Exists (fun m : Nat => And (IsPrimeNat q) (And (NatDvd q N) (q = 4 * m + 3)))) :=
(Nat.rec (fun N kN hle hN => False.elim (by {
rw [hN] at hle; exact nat_not_lt_of_le hle (nat_le_of_add_eq (4 * kN + 2) (by { rw [Nat.add_comm 1 _, Nat.add_assoc (4 * kN) 2 1] })) }))
(fun fl ih N kN hle hN => Exists.elim (exists_prime_divisor_of_ge2 N (by {
rw [hN]; exact nat_le_of_add_eq (4 * kN + 1) (by { rw [Nat.add_comm 2 _, Nat.add_assoc (4 * kN) 1 2] }) }))
(fun p hp => Exists.elim hp.2 (fun M hM => mod4_cases (Nat.div_add_mod p 4)
(fun hp0 => False.elim (m4f_a0 (p / 4) M N kN p hM hN hp0))
(fun hp1 => (fun s1 => m4f_lift hM (ih M (M / 4) s1.1 s1.2)) (m4f_a1 fl N kN p M (p / 4) hle hN hp.1.1 hM hp1))
(fun hp2 => False.elim (m4f_a2 (p / 4) M N kN p hM hN hp2))
(fun hp3 => Exists.intro p (Exists.intro (p / 4) (And.intro hp.1 (And.intro hp.2 (Eq.symm hp3)))))))) fuel)
theorem mod4_eq_3_has_prime_factor_mod4_eq_3 (N kN : Nat) (hN : N = 4 * kN + 3) :
Exists (fun q : Nat => Exists (fun m : Nat => And (IsPrimeNat q) (And (NatDvd q N) (q = 4 * m + 3)))) :=
(m4f N N kN (Nat.le_refl N) hN)
private theorem isq_p (a b : Int) : (a + b) * (a + b) + b * b = (a * a + 2 * (b * b)) + 2 * (a * b) := by {
rw [Int.add_mul a b (a + b), Int.mul_add a a b, Int.mul_add b a b, Int.mul_comm b a,
Int.add_comm (a * b) (b * b), ia4 (a * a) (a * b) (b * b) (a * b), ias (a * b),
ia3r (a * a + b * b) (2 * (a * b)) (b * b), Int.add_assoc (a * a) (b * b) (b * b), ias (b * b)] }
private theorem sq_u (x y : Int) : (x + 2 * y) * (x + 2 * y) = (x * x + 4 * (y * y)) + 4 * (x * y) := by {
have m1 : x * (2 * y) = 2 * (x * y) := by { rw [<- Int.mul_assoc x 2 y, Int.mul_comm x 2, Int.mul_assoc 2 x y] };
have m2 : (2 * y) * x = 2 * (x * y) := by { rw [Int.mul_assoc 2 y x, Int.mul_comm y x] };
have m3 : (2 * y) * (2 * y) = 4 * (y * y) := im4 2 y 2 y;
have m4 : 2 * (x * y) + 2 * (x * y) = 4 * (x * y) := by { have e : (4 : Int) = 2 + 2 := rfl; rw [e, Int.add_mul 2 2 (x * y)] };
rw [Int.add_mul x (2 * y) (x + 2 * y), Int.mul_add x x (2 * y), Int.mul_add (2 * y) x (2 * y),
m1, m2, m3, Int.add_comm (2 * (x * y)) (4 * (y * y)), ia4 (x * x) (2 * (x * y)) (4 * (y * y)) (2 * (x * y)), m4] }
theorem sophie_germain_biquadratic_identity (a b : Int) :
(a * a) * (a * a) + 4 * ((b * b) * (b * b)) = ((a - b) * (a - b) + b * b) * ((a + b) * (a + b) + b * b) := by {
have h1 : (a - b) * (a - b) + b * b = (a * a + 2 * (b * b)) - 2 * (a * b) := by {
have hm := isq_p a (- b);
rw [Int.neg_mul b (- b), Int.mul_neg b b, Int.neg_neg, Int.mul_neg a b, Int.mul_neg 2 (a * b),
<- @Int.sub_eq_add_neg a b, <- @Int.sub_eq_add_neg (a * a + 2 * (b * b)) (2 * (a * b))] at hm;
exact hm };
have hv2 : (2 * (a * b)) * (2 * (a * b)) = 4 * ((a * a) * (b * b)) := by { have c4 : (2 : Int) * 2 = 4 := rfl; rw [im4 2 (a * b) 2 (a * b), im4 a b a b, c4] };
rw [h1, isq_p a b, ids (a * a + 2 * (b * b)) (2 * (a * b)), hv2, sq_u (a * a) (b * b), int_add_sub_cancel] }
private theorem os4 (s : Nat) : (2 * s + 1) * (2 * s + 1) = 4 * (s * s + s) + 1 := by {
have s2 : 2 * s + 2 * s = 4 * s := by { have e : 4 = 2 + 2 := rfl; rw [e, Nat.add_mul 2 2 s] };
have c4 : 2 * 2 = 4 := rfl;
rw [Nat.mul_add (2 * s + 1) (2 * s) 1, Nat.mul_one, Nat.add_mul (2 * s) 1 (2 * s), Nat.one_mul,
nm4 2 s 2 s, <- Nat.add_assoc (2 * 2 * (s * s) + 2 * s) (2 * s) 1,
Nat.add_assoc (2 * 2 * (s * s)) (2 * s) (2 * s), s2, c4, <- Nat.mul_add 4 (s * s) s] }
private theorem oso_r (s d K kd r : Nat) (hr : r + 1 < 4) (hoff : (2 * s + 1) * (2 * s + 1) + d = 4 * K) (hdr : 4 * kd + r = d) : False := by {
have h0 : r + 1 = 0 := (m4u (s * s + s + kd) K (r + 1) 0 hr lt04 (by {
have hz : 4 * K + 0 = 4 * K := rfl;
rw [hz, Nat.mul_add 4 (s * s + s) kd, <- hoff, <- hdr, os4 s, na4 (4 * (s * s + s)) 1 (4 * kd) r, Nat.add_comm 1 r] }));
cases h0 }
private theorem oso (s d K : Nat) (hoff : (2 * s + 1) * (2 * s + 1) + d = 4 * K) : Exists (fun kd : Nat => d = 4 * kd + 3) :=
(Exists.intro (d / 4) (mod4_cases (Nat.div_add_mod d 4)
(fun h => False.elim (oso_r s d K (d / 4) 0 (nat_le_of_add_eq 2 rfl) hoff h))
(fun h => False.elim (oso_r s d K (d / 4) 1 (nat_le_of_add_eq 1 rfl) hoff h))
(fun h => False.elim (oso_r s d K (d / 4) 2 (nat_le_of_add_eq 0 rfl) hoff h))
(fun h => Eq.symm h)))
private theorem nd1_s {q c' : Nat} (hq : IsPrimeNat q) (hc : 1 = q * (c' + 1)) : False := by {
have hm := Nat.mul_le_mul hq.1 (le1s c'); rw [Nat.mul_one, <- hc] at hm; exact nat_not_lt_of_le hm (Nat.le_refl 2) }
private theorem nd1 {q : Nat} (hq : IsPrimeNat q) (hd1 : NatDvd q 1) : False :=
(Exists.elim hd1 (fun c hc => by { cases c with | zero => rw [Nat.mul_zero] at hc; cases hc | succ c' => exact nd1_s hq hc }))
private theorem cov_id (T d w v q_quot : Nat) (hoff : T + d = 4 * (w * w) * v)
(hdvd : T * (w * w) * (v + 1) = d * q_quot) : T * (T + (2 * w) * (2 * w)) + T * d = 4 * (d * q_quot) := by {
have h4w : (2 * w) * (2 * w) = 4 * (w * w) := nm4 2 w 2 w;
have hl : 4 * (T * (w * w) * (v + 1)) = T * (T + (2 * w) * (2 * w)) + T * d := by {
rw [<- Nat.mul_assoc 4 (T * (w * w)) (v + 1), <- Nat.mul_assoc 4 T (w * w), Nat.mul_comm 4 T,
Nat.mul_assoc T 4 (w * w), Nat.mul_assoc T (4 * (w * w)) (v + 1), Nat.mul_add (4 * (w * w)) v 1,
Nat.mul_one, <- hoff, h4w, na3r T d (4 * (w * w)), Nat.mul_add T (T + 4 * (w * w)) d] };
rw [<- hl, hdvd] }
theorem clpd_quadratic_covering_obstruction (s d : Nat) :
(And (forall (v k : Nat), (2 * s + 1) * (2 * s + 1) + d = 4 * v -> (2 * s + 1) * (2 * s + 1) + 1 = d * k -> False)
(forall (w v q_quot : Nat), myGcd d (2 * s + 1) = 1 -> (2 * s + 1) * (2 * s + 1) + d = 4 * (w * w) * v ->
((2 * s + 1) * (2 * s + 1)) * (w * w) * (v + 1) = d * q_quot -> False)) := by {
let t := 2 * s + 1;
exact (And.intro (fun v k hoff hlin => Exists.elim (oso s d v hoff) (fun kd hkd =>
Exists.elim (mod4_eq_3_has_prime_factor_mod4_eq_3 d kd hkd) (fun q hq_ex =>
Exists.elim hq_ex (fun m hm_ex => Exists.elim hm_ex.2.1 (fun cd hcd =>
nd1 hm_ex.1 (prime_mod4_eq_3_sum_squares_obstruction q m t 1 hm_ex.1 hm_ex.2.2
(Exists.intro (cd * k) (by { dsimp only [t]; rw [Nat.mul_one, hlin, hcd, Nat.mul_assoc q cd k] }))).2)))))
(fun w v q_quot hcop hoff hdvd => Exists.elim (oso s d ((w * w) * v) (by { rw [<- Nat.mul_assoc 4 (w * w) v]; exact hoff }))
(fun kd hkd => Exists.elim (mod4_eq_3_has_prime_factor_mod4_eq_3 d kd hkd) (fun q hq_ex =>
Exists.elim hq_ex (fun m hm_ex => Exists.elim hm_ex.2.1 (fun cd hcd => by {
have hq1 : 1 <= q := nat_le_trans (nat_le_of_add_eq 1 rfl) hm_ex.1.1;
have hnq_t : Not (NatDvd q t) := (fun hqt => by {
have hgcd := (myGcd_bezout_spec d t).2.2.1 q hm_ex.2.1 hqt;
dsimp only [t] at hgcd; rw [hcop] at hgcd; exact nd1 hm_ex.1 hgcd });
have hd_tot : NatDvd q ((t * t) * (t * t + (2 * w) * (2 * w)) + (t * t) * d) :=
(Exists.intro (4 * (cd * q_quot)) (by {
rw [cov_id (t * t) d w v q_quot hoff hdvd, hcd, Nat.mul_assoc q cd q_quot,
<- Nat.mul_assoc 4 q (cd * q_quot), Nat.mul_comm 4 q, Nat.mul_assoc q 4 (cd * q_quot)] }));
have hd_left : NatDvd q ((t * t) * (t * t + (2 * w) * (2 * w))) :=
(ddr hq1 hd_tot (Exists.intro ((t * t) * cd) (by {
rw [hcd, <- Nat.mul_assoc (t * t) q cd, Nat.mul_comm (t * t) q, Nat.mul_assoc q (t * t) cd] })));
exact (Or.elim (prime_dvd_mul hm_ex.1 hd_left)
(fun hdt2 => Or.elim (prime_dvd_mul hm_ex.1 hdt2) (fun h => hnq_t h) (fun h => hnq_t h))
(fun hdsum => hnq_t (prime_mod4_eq_3_sum_squares_obstruction q m t (2 * w) hm_ex.1 hm_ex.2.2 hdsum).1)) }))))))}

end ErdosStraus

end CLPD

-- =============================================================================

-- Complete Axiom Footprint Audit (21 Public Theorems)

-- =============================================================================

#print axioms CLPD.ErdosStraus.exists_prime_divisor_of_ge2
#print axioms CLPD.ErdosStraus.esc_mul_scale
#print axioms CLPD.ErdosStraus.esc_base_primes_2_3_5_7
#print axioms CLPD.ErdosStraus.esc_odd_prime_denominator_divisibility
#print axioms CLPD.ErdosStraus.esc_term_lower_bound
#print axioms CLPD.ErdosStraus.esc_archimedean_corridor_window
#print axioms CLPD.ErdosStraus.esc_reduces_to_odd_primes
#print axioms CLPD.ErdosStraus.two_unit_fraction_divisor_identity
#print axioms CLPD.ErdosStraus.esc_iff_clpd_offset_divisor_ledger
#print axioms CLPD.ErdosStraus.clpd_type2_offset_kernel
#print axioms CLPD.ErdosStraus.clpd_type1_abv_linear_kernel
#print axioms CLPD.ErdosStraus.clpd_mod3_eq_2_direct_identity
#print axioms CLPD.ErdosStraus.clpd_mod840_complete_dichotomy
#print axioms CLPD.ErdosStraus.mordell_prime_conjecture_implies_global_erdos_straus
#print axioms CLPD.ErdosStraus.erdos_straus_unconditional_all_n_le_10368
#print axioms CLPD.ErdosStraus.prime_dvd_interior_binom
#print axioms CLPD.ErdosStraus.fermat_little_theorem_prime
#print axioms CLPD.ErdosStraus.prime_mod4_eq_3_sum_squares_obstruction
#print axioms CLPD.ErdosStraus.mod4_eq_3_has_prime_factor_mod4_eq_3
#print axioms CLPD.ErdosStraus.sophie_germain_biquadratic_identity
#print axioms CLPD.ErdosStraus.clpd_quadratic_covering_obstruction
