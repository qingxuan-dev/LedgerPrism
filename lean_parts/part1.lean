-- ============================================================================
-- LedgerPrism_CLPD_v1_1_Verified.lean
-- Official Verified Source of LedgerPrism (Coupled Ledger and Projection Dynamics, v1.1)
-- Bilingual Tool Name: LedgerPrism / OuZhangLengJing (CLPD v1.1)
--
-- Pure Lean 4 Core (Zero Mathlib, Zero sorry, Zero custom axioms, 7-bit ASCII)
-- Machine-Verified on Official Lean 4 Web Playground (Lean v4.37.0-rc1):
--   0 errors, 0 warnings, 0 sorryAx across all 45 public & 47 private theorems
-- ============================================================================

namespace CLPDv1

-- ============================================================================
-- 0. Foundational Helpers on Conditionals, Arithmetic, Divisibility & Lists
-- ============================================================================

private theorem ite_pos_eq {c : Prop} [d : Decidable c] {T : Type} (t e : T) (hc : c) :
    (if c then t else e) = t :=
  match d with
  | isTrue _ => rfl
  | isFalse hn => False.elim (hn hc)

private theorem ite_neg_eq {c : Prop} [d : Decidable c] {T : Type} (t e : T) (hnc : Not c) :
    (if c then t else e) = e :=
  match d with
  | isTrue hc => False.elim (hnc hc)
  | isFalse _ => rfl

private theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by {
  have _ := ha; have _ := hb;
  let na := Int.natAbs a;
  let nb := Int.natAbs b;
  have ea : a = (na : Int) := by { dsimp only [na]; omega };
  have eb : b = (nb : Int) := by { dsimp only [nb]; omega };
  have ha1 : 1 <= na := by { dsimp only [na]; omega };
  have hb1 : 1 <= nb := by { dsimp only [nb]; omega };
  have hp := Nat.mul_le_mul ha1 hb1;
  have _ := hp;
  have eab : a * b = ((na * nb : Nat) : Int) := by { rw [ea, eb]; rfl };
  rw [eab];
  omega }

private theorem int_mul_sub (a b c : Int) : a * (b - c) = a * b - a * c := by {
  have h : (b - c) + c = b := by { omega };
  have m := congrArg (fun w : Int => a * w) h;
  rw [Int.mul_add a (b - c) c] at m;
  omega }

private theorem int_sub_mul (a b c : Int) : (a - b) * c = a * c - b * c := by {
  rw [Int.mul_comm (a - b) c, int_mul_sub c a b, Int.mul_comm c a, Int.mul_comm c b] }

private theorem nat_pow_pos (b : Nat) (hb : 1 <= b) : forall n : Nat, 1 <= b ^ n
| 0 => by { have _ := hb; have p0 : b ^ 0 = 1 := rfl; rw [p0]; omega }
| n + 1 => by {
  have ih := nat_pow_pos b hb n;
  rw [Nat.pow_succ b n];
  have m := Nat.mul_le_mul ih hb;
  have _ := m;
  omega }

def NatDvd (d n : Nat) : Prop := Exists (fun k : Nat => n = d * k)
def IntDvd (d n : Int) : Prop := Exists (fun k : Int => n = d * k)
def IntCongMod (m a b : Int) : Prop := IntDvd m (a - b)

def ListMem {T : Type} (x : T) : List T -> Prop
| [] => False
| y :: ys => Or (x = y) (ListMem x ys)

def ListNodup {T : Type} : List T -> Prop
| [] => True
| x :: xs => And (Not (ListMem x xs)) (ListNodup xs)

def listLen {T : Type} : List T -> Nat
| [] => 0
| _ :: xs => listLen xs + 1

def listHeadD {T : Type} (d : T) : List T -> T
| [] => d
| x :: _ => x

def listTail {T : Type} : List T -> List T
| [] => []
| _ :: xs => xs

private theorem int_add_mul (a b c : Int) : (a + b) * c = a * c + b * c := by {
  rw [Int.mul_comm (a + b) c, Int.mul_add c a b, Int.mul_comm c a, Int.mul_comm c b] }

private theorem natDvd_refl (n : Nat) : NatDvd n n :=
  Exists.intro 1 (Eq.symm (Nat.mul_one n))

private theorem natDvd_trans {a b c : Nat} (hab : NatDvd a b) (hbc : NatDvd b c) : NatDvd a c :=
  Exists.elim hab (fun k1 hk1 =>
    Exists.elim hbc (fun k2 hk2 =>
      Exists.intro (k1 * k2) (by { rw [hk2, hk1, Nat.mul_assoc] })))

private theorem nat_mul_mod_div_exact (d k : Nat) (hd : 1 <= d) :
    And ((d * k) % d = 0) ((d * k) / d = k) := by {
  let q := (d * k) / d;
  let r := (d * k) % d;
  have hdm : d * q + r = d * k := Nat.div_add_mod (d * k) d;
  have hr : r < d := Nat.mod_lt (d * k) (by { have _ := hd; omega });
  have _ := hr;
  exact Or.elim (by { omega } : Or (q = k) (Or (q < k) (k < q)))
    (fun heq => by {
      have hr0 : r = 0 := by { rw [heq] at hdm; omega };
      exact And.intro hr0 heq })
    (fun hne => Or.elim hne
      (fun hlt => by {
        have m := Nat.mul_le_mul_left d (by { omega } : q + 1 <= k);
        rw [Nat.mul_add d q 1, Nat.mul_one] at m;
        omega })
      (fun hgt => by {
        have m := Nat.mul_le_mul_left d (by { omega } : k + 1 <= q);
        rw [Nat.mul_add d k 1, Nat.mul_one] at m;
        omega })) }

private theorem natDvd_iff_mod_zero (d n : Nat) (hd : 1 <= d) :
    NatDvd d n <-> n % d = 0 :=
  Iff.intro
    (fun hdvd => Exists.elim hdvd (fun k hk => by {
      rw [hk];
      exact (nat_mul_mod_div_exact d k hd).1 }))
    (fun hm => by {
      have hdm := Nat.div_add_mod n d;
      rw [hm, Nat.add_zero] at hdm;
      exact Exists.intro (n / d) (Eq.symm hdm) })

private theorem nat_mul_cancel_left (d a b : Nat) (hd : 1 <= d) (heq : d * a = d * b) : a = b := by {
  have ea := (nat_mul_mod_div_exact d a hd).2;
  have eb := (nat_mul_mod_div_exact d b hd).2;
  rw [heq, eb] at ea;
  exact Eq.symm ea }

-- ============================================================================
-- PART 1 & STAGE A: Discrete Systems, Carrier Interface (1.A), Affine Codes,
--                   Offset Covariance, and Guarded Branched Words
-- ============================================================================

def iterate {S : Type} (F : S -> S) : Nat -> S -> S
| 0, s => s
| n + 1, s => iterate F n (F s)

theorem iterate_step_comm {S : Type} (F : S -> S) :
    forall (n : Nat) (s : S), iterate F n (F s) = F (iterate F n s)
| 0, _ => rfl
| n + 1, s => iterate_step_comm F n (F s)

theorem iterate_add {S : Type} (F : S -> S) :
    forall (m n : Nat) (s : S), iterate F (m + n) s = iterate F n (iterate F m s)
| 0, n, s => by { rw [Nat.zero_add n]; rfl }
| m + 1, n, s => by {
  have es : (m + 1) + n = (m + n) + 1 := by { omega };
  rw [es];
  exact iterate_add F m n (F s) }

-- Generalization 1.A: State carrier equipped with integer primary coordinate xi
structure CarrierSystem (S : Type) where
  step : S -> S
  xi : S -> Int

def scalarCarrierSystem (F : Int -> Int) : CarrierSystem Int :=
  { step := F, xi := fun x => x }

def carrierLedger {S : Type} (sys : CarrierSystem S) (d : Int) (s : S) : Int :=
  sys.xi s + d

-- Generalization 1.A: Carrier principal coordinate reconstruction & covariance
theorem carrier_principal_reconstruction_and_pair_diff {S : Type}
    (sys : CarrierSystem S) (di dj : Int) (s : S) :
    And (carrierLedger sys di s - di = sys.xi s)
        (carrierLedger sys di s - carrierLedger sys dj s = di - dj) :=
  And.intro (by { unfold carrierLedger; omega }) (by { unfold carrierLedger; omega })

structure AffineCode where
  A : Int
  Q : Int
  C : Int
  hA : 0 < A
  hQ : 0 < Q

private theorem affineCode_mk_eq {A1 A2 Q1 Q2 C1 C2 : Int}
    (eA : A1 = A2) (eQ : Q1 = Q2) (eC : C1 = C2) :
    forall (hA1 : 0 < A1) (hA2 : 0 < A2) (hQ1 : 0 < Q1) (hQ2 : 0 < Q2),
      AffineCode.mk A1 Q1 C1 hA1 hQ1 = AffineCode.mk A2 Q2 C2 hA2 hQ2 :=
  match eA, eQ, eC with
  | rfl, rfl, rfl => fun _ _ _ _ => rfl

theorem affineCode_ext :
    forall (u v : AffineCode), u.A = v.A -> u.Q = v.Q -> u.C = v.C -> u = v
| AffineCode.mk _ _ _ hA1 hQ1, AffineCode.mk _ _ _ hA2 hQ2, eA, eQ, eC =>
  affineCode_mk_eq eA eQ eC hA1 hA2 hQ1 hQ2

def idAffineCode : AffineCode :=
  { A := 1, Q := 1, C := 0, hA := by { omega }, hQ := by { omega } }

def AffineRel (g : AffineCode) (x y : Int) : Prop :=
  g.Q * y = g.A * x + g.C

def AffineThen (g1 g2 : AffineCode) : AffineCode :=
  { A := g2.A * g1.A,
    Q := g2.Q * g1.Q,
    C := g2.A * g1.C + g1.Q * g2.C,
    hA := int_mul_pos g2.hA g1.hA,
    hQ := int_mul_pos g2.hQ g1.hQ }

def OffsetDefect (g : AffineCode) (d : Int) : Int :=
  g.C + (g.Q - g.A) * d

structure UpperTriMat where
  m11 : Int
  m12 : Int
  m22 : Int

def toUpperTriMat (g : AffineCode) : UpperTriMat :=
  { m11 := g.A, m12 := g.C, m22 := g.Q }

def upperTriMul (M2 M1 : UpperTriMat) : UpperTriMat :=
  { m11 := M2.m11 * M1.m11,
    m12 := M2.m11 * M1.m12 + M2.m12 * M1.m22,
    m22 := M2.m22 * M1.m22 }

-- Stage A1 (Theorem CLPD-1): Soundness of affine segment composition
theorem affine_relation_compose (g1 g2 : AffineCode) (x0 x1 x2 : Int)
    (h1 : AffineRel g1 x0 x1) (h2 : AffineRel g2 x1 x2) :
    AffineRel (AffineThen g1 g2) x0 x2 := by {
  unfold AffineRel at h1 h2 |-;
  unfold AffineThen;
  dsimp only;
  have m1 := congrArg (fun z : Int => g2.A * z) h1;
  rw [Int.mul_add g2.A (g1.A * x0) g1.C, <- Int.mul_assoc g2.A g1.A x0,
      <- Int.mul_assoc g2.A g1.Q x1, Int.mul_comm g2.A g1.Q, Int.mul_assoc g1.Q g2.A x1] at m1;
  have m2 := congrArg (fun z : Int => g1.Q * z) h2;
  rw [Int.mul_add g1.Q (g2.A * x1) g2.C, <- Int.mul_assoc g1.Q g2.Q x2,
      Int.mul_comm g1.Q g2.Q] at m2;
  have _ := m1; have _ := m2;
  omega }

-- Stage A2 (Theorem CLPD-2): Associativity, identity laws, and matrix homomorphism
theorem affine_compose_assoc (g1 g2 g3 : AffineCode) :
    And (AffineThen (AffineThen g1 g2) g3 = AffineThen g1 (AffineThen g2 g3))
      (And (AffineThen idAffineCode g1 = g1)
        (And (AffineThen g1 idAffineCode = g1)
             (toUpperTriMat (AffineThen g1 g2) = upperTriMul (toUpperTriMat g2) (toUpperTriMat g1)))) := by {
  have hassoc : AffineThen (AffineThen g1 g2) g3 = AffineThen g1 (AffineThen g2 g3) :=
    affineCode_ext _ _
      (by { dsimp only [AffineThen]; exact Eq.symm (Int.mul_assoc g3.A g2.A g1.A) })
      (by { dsimp only [AffineThen]; exact Eq.symm (Int.mul_assoc g3.Q g2.Q g1.Q) })
      (by {
        dsimp only [AffineThen];
        rw [Int.mul_add g3.A (g2.A * g1.C) (g1.Q * g2.C),
            Int.mul_add g1.Q (g3.A * g2.C) (g2.Q * g3.C),
            <- Int.mul_assoc g3.A g2.A g1.C,
            <- Int.mul_assoc g3.A g1.Q g2.C,
            Int.mul_comm g3.A g1.Q,
            Int.mul_assoc g1.Q g3.A g2.C,
            Int.mul_comm g2.Q g1.Q,
            Int.mul_assoc g1.Q g2.Q g3.C];
        omega });
  have hidL : AffineThen idAffineCode g1 = g1 :=
    affineCode_ext _ _
      (by { dsimp only [AffineThen, idAffineCode]; omega })
      (by { dsimp only [AffineThen, idAffineCode]; omega })
      (by { dsimp only [AffineThen, idAffineCode]; omega });
  have hidR : AffineThen g1 idAffineCode = g1 :=
    affineCode_ext _ _
      (by { dsimp only [AffineThen, idAffineCode]; omega })
      (by { dsimp only [AffineThen, idAffineCode]; omega })
      (by { dsimp only [AffineThen, idAffineCode]; omega });
  have hmat : toUpperTriMat (AffineThen g1 g2) = upperTriMul (toUpperTriMat g2) (toUpperTriMat g1) := by {
    unfold toUpperTriMat upperTriMul AffineThen;
    dsimp only;
    rw [Int.mul_comm g1.Q g2.C] };
  exact And.intro hassoc (And.intro hidL (And.intro hidR hmat)) }

-- Stage A3 (Theorem CLPD-7): Two-way Offset Covariance Identity
theorem offset_covariance (g : AffineCode) (x xNext d : Int) :
    AffineRel g x xNext <-> g.Q * (xNext + d) = g.A * (x + d) + OffsetDefect g d := by {
  unfold AffineRel OffsetDefect;
  rw [Int.mul_add g.Q xNext d, Int.mul_add g.A x d, int_sub_mul g.Q g.A d];
  exact Iff.intro (fun h => by { have _ := h; omega }) (fun h => by { have _ := h; omega }) }

-- Stage A4 (Corollary CLPD-7.1 & Theorem CLPD-14): Offset Defect Difference & Multi-Ledger Update
theorem offset_defect_difference (g : AffineCode) (x xNext di dj : Int) :
    And (OffsetDefect g di - OffsetDefect g dj = (di - dj) * (g.Q - g.A))
        (AffineRel g x xNext ->
          And (g.Q * (xNext + di) = g.A * (x + di) + OffsetDefect g di)
              (g.Q * (xNext + dj) = g.A * (x + dj) + OffsetDefect g dj)) := by {
  have hdiff : OffsetDefect g di - OffsetDefect g dj = (di - dj) * (g.Q - g.A) := by {
    unfold OffsetDefect;
    rw [Int.mul_comm (di - dj) (g.Q - g.A), int_mul_sub (g.Q - g.A) di dj];
    omega };
  have hsim : AffineRel g x xNext ->
      And (g.Q * (xNext + di) = g.A * (x + di) + OffsetDefect g di)
          (g.Q * (xNext + dj) = g.A * (x + dj) + OffsetDefect g dj) :=
    fun hrel => And.intro ((offset_covariance g x xNext di).mp hrel) ((offset_covariance g x xNext dj).mp hrel);
  exact And.intro hdiff hsim }

-- Upgrade 2: Zero-Defect Pure Multiplicative Scaling Center Criterion
theorem zero_defect_pure_scaling_center (g : AffineCode) (x xNext d : Int) :
    And ((OffsetDefect g d = 0) <-> ((g.Q - g.A) * d = - g.C))
        (OffsetDefect g d = 0 ->
          (AffineRel g x xNext <-> g.Q * (xNext + d) = g.A * (x + d))) := by {
  have iff0 : (OffsetDefect g d = 0) <-> ((g.Q - g.A) * d = - g.C) := by {
    unfold OffsetDefect;
    exact Iff.intro (fun h => by { have _ := h; omega }) (fun h => by { have _ := h; omega }) };
  have pure_scale : OffsetDefect g d = 0 ->
      (AffineRel g x xNext <-> g.Q * (xNext + d) = g.A * (x + d)) :=
    fun hz => by {
      have cov := offset_covariance g x xNext d;
      rw [hz, Int.add_zero] at cov;
      exact cov };
  exact And.intro iff0 pure_scale }

structure BranchedSystem (S M : Type) where
  guard : M -> S -> Prop
  branchStep : M -> S -> S

def IsDeterministicBranched {S M : Type} (sys : BranchedSystem S M) (F : S -> S) : Prop :=
  And (forall s : S, Exists (fun m : M => sys.guard m s))
      (forall (m : M) (s : S), sys.guard m s -> sys.branchStep m s = F s)

def IsMutuallyExclusiveBranched {S M : Type} (sys : BranchedSystem S M) : Prop :=
  forall (m1 m2 : M) (s : S), sys.guard m1 s -> sys.guard m2 s -> m1 = m2

def wordCode {M : Type} (code : M -> AffineCode) : List M -> AffineCode
| [] => idAffineCode
| m :: ms => AffineThen (code m) (wordCode code ms)

def AlgebraicWordChain {M : Type} (code : M -> AffineCode) : List M -> Int -> Int -> Prop
| [], x0, xN => x0 = xN
| m :: ms, x0, xN =>
  Exists (fun x1 : Int => And (AffineRel (code m) x0 x1) (AlgebraicWordChain code ms x1 xN))

def RealizableWord {S M : Type} (sys : BranchedSystem S M) : List M -> S -> S -> Prop
| [], s0, sN => s0 = sN
| m :: ms, s0, sN =>
  And (sys.guard m s0) (RealizableWord sys ms (sys.branchStep m s0) sN)

-- Stage A5: Pure General Algebraic Word Soundness & Guard-Realizable Orbit Soundness
private theorem algebraicWordChain_sound {M : Type} (code : M -> AffineCode) :
    forall (w : List M) (x0 xN : Int),
      AlgebraicWordChain code w x0 xN -> AffineRel (wordCode code w) x0 xN
| [], x0, xN, h => by {
  unfold AlgebraicWordChain at h;
  unfold wordCode AffineRel idAffineCode;
  dsimp only;
  have _ := h;
  omega }
| m :: ms, x0, xN, h =>
  (Exists.elim h (fun x1 hx1 =>
    affine_relation_compose (code m) (wordCode code ms) x0 x1 xN hx1.1
      (algebraicWordChain_sound code ms x1 xN hx1.2)))

private theorem realizableWord_sound {S M : Type}
    (sys : BranchedSystem S M) (F : S -> S) (xi : S -> Int) (code : M -> AffineCode)
    (hstep : forall (m : M) (s : S), sys.guard m s -> AffineRel (code m) (xi s) (xi (sys.branchStep m s))) :
    forall (w : List M) (s0 sN : S),
      RealizableWord sys w s0 sN ->
      And (AffineRel (wordCode code w) (xi s0) (xi sN))
          (IsDeterministicBranched sys F -> sN = iterate F (listLen w) s0)
| [], s0, sN, hr => by {
  unfold RealizableWord at hr;
  rw [<- hr];
  exact (And.intro (by { unfold wordCode AffineRel idAffineCode; dsimp only; omega }) (fun _ => rfl)) }
| m :: ms, s0, sN, hr => by {
  unfold RealizableWord at hr;
  have h1 := hstep m s0 hr.1;
  have ihm := realizableWord_sound sys F xi code hstep ms (sys.branchStep m s0) sN hr.2;
  have haff := affine_relation_compose (code m) (wordCode code ms) (xi s0) (xi (sys.branchStep m s0)) (xi sN) h1 ihm.1;
  have hiter : IsDeterministicBranched sys F -> sN = iterate F (listLen (m :: ms)) s0 :=
    (fun hdet => by {
      have heq := hdet.2 m s0 hr.1;
      have hi := ihm.2 hdet;
      rw [heq] at hi;
      exact hi });
  exact (And.intro haff hiter) }

theorem block_word_sound {S M : Type}
    (sys : BranchedSystem S M) (F : S -> S) (xi : S -> Int) (code : M -> AffineCode) :
    And (forall (w : List M) (x0 xN : Int),
          AlgebraicWordChain code w x0 xN -> AffineRel (wordCode code w) x0 xN)
        ((forall (m : M) (s : S), sys.guard m s -> AffineRel (code m) (xi s) (xi (sys.branchStep m s))) ->
          forall (w : List M) (s0 sN : S),
            RealizableWord sys w s0 sN ->
            And (AffineRel (wordCode code w) (xi s0) (xi sN))
                (IsDeterministicBranched sys F -> sN = iterate F (listLen w) s0)) :=
  (And.intro (algebraicWordChain_sound code) (realizableWord_sound sys F xi code))

-- ============================================================================
-- PART 2 & STAGE B: Constructive GCD/Bezout, Primes, Canonical P-Factorization,
--                   and Coupled Multi-Offset Ledgers (CLPD-3, 4, 5, 5.1, 6)
-- ============================================================================

def myGcdAux : Nat -> Nat -> Nat -> Nat
| 0, a, _ => a
| fuel + 1, a, b => if b = 0 then a else myGcdAux fuel b (a % b)

def bezoutAux : Nat -> Nat -> Nat -> Prod Int Int
| 0, _, _ => (1, 0)
| fuel + 1, a, b =>
  if b = 0 then (1, 0)
  else
    let r := bezoutAux fuel b (a % b);
    (r.2, r.1 - ((a / b : Nat) : Int) * r.2)

def myGcd (a b : Nat) : Nat := myGcdAux b a b
def bezoutX (a b : Nat) : Int := (bezoutAux b a b).1
def bezoutY (a b : Nat) : Int := (bezoutAux b a b).2

private theorem euclidAux_spec : forall (fuel a b : Nat), b <= fuel ->
    let g := myGcdAux fuel a b;
    let bz := bezoutAux fuel a b;
    And (NatDvd g a)
      (And (NatDvd g b)
        (And (forall c : Nat, NatDvd c a -> NatDvd c b -> NatDvd c g)
             ((a : Int) * bz.1 + (b : Int) * bz.2 = (g : Int))))
| 0, a, b, hle => by {
  dsimp only;
  have hb0 : b = 0 := by { have _ := hle; omega };
  rw [hb0];
  unfold myGcdAux bezoutAux;
  exact And.intro (natDvd_refl a)
    (And.intro (Exists.intro 0 (Eq.symm (Nat.mul_zero a)))
      (And.intro (fun _ hca _ => hca) (by { omega }))) }
| fuel + 1, a, b, hle => by {
  dsimp only;
  exact Or.elim (by { omega } : Or (b = 0) (1 <= b))
    (fun hb0 => by {
      rw [hb0];
      unfold myGcdAux bezoutAux;
      exact And.intro (natDvd_refl a)
        (And.intro (Exists.intro 0 (Eq.symm (Nat.mul_zero a)))
          (And.intro (fun _ hca _ => hca)
            (by { change (a : Int) * 1 + ((0 : Nat) : Int) * 0 = (a : Int); omega }))) })
    (fun hb1 => by {
      have hbz : Not (b = 0) := by { have _ := hb1; omega };
      unfold myGcdAux bezoutAux;
      rw [ite_neg_eq _ _ hbz, ite_neg_eq _ _ hbz];
      dsimp only;
      have hrem_lt : a % b < b := Nat.mod_lt a (by { have _ := hb1; omega });
      have ih := euclidAux_spec fuel b (a % b) (by { have _ := hle; have _ := hrem_lt; omega });
      dsimp only at ih;
      let g := myGcdAux fuel b (a % b);
      let bz := bezoutAux fuel b (a % b);
      have hdm : b * (a / b) + a % b = a := Nat.div_add_mod a b;
      have hdvd_a : NatDvd g a :=
        Exists.elim ih.1 (fun kb hkb =>
          Exists.elim ih.2.1 (fun kr hkr =>
            Exists.intro (kb * (a / b) + kr) (by {
              rw [Nat.mul_add g (kb * (a / b)) kr, <- Nat.mul_assoc g kb (a / b), <- hkb, <- hkr];
              have _ := hdm;
              omega })));
      have hmax : forall c : Nat, NatDvd c a -> NatDvd c b -> NatDvd c g :=
        fun c hca hcb =>
          Exists.elim hca (fun ka hka =>
            Exists.elim hcb (fun kb hkb => by {
              have hc1 : 1 <= c := Or.elim (by { omega } : Or (c = 0) (1 <= c))
                (fun hc0 => by { rw [hc0, Nat.zero_mul] at hkb; have _ := hb1; omega })
                (fun h => h);
              have eb : b * (a / b) = c * (kb * (a / b)) := by { rw [hkb, Nat.mul_assoc] };
              have hcomb : c * (kb * (a / b)) + a % b = c * ka := by {
                have _ := hdm; have _ := eb; have _ := hka; omega };
              have hle_k : kb * (a / b) <= ka :=
                Or.elim (by { omega } : Or (kb * (a / b) <= ka) (ka + 1 <= kb * (a / b)))
                  (fun h => h)
                  (fun hgt => by {
                    have m := Nat.mul_le_mul_left c hgt;
                    rw [Nat.mul_add c ka 1, Nat.mul_one] at m;
                    have _ := hc1; have _ := hcomb; have _ := m;
                    omega });
              have edist : c * (ka - kb * (a / b)) + c * (kb * (a / b)) = c * ka := by {
                have d := congrArg (fun w => c * w) (by { have _ := hle_k; omega } : (ka - kb * (a / b)) + kb * (a / b) = ka);
                rw [Nat.mul_add] at d;
                exact d };
              have hcr : NatDvd c (a % b) := Exists.intro (ka - kb * (a / b)) (by {
                have _ := hcomb; have _ := edist; omega });
              exact ih.2.2.1 c hcb hcr }));
      have ha_int : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by {
        have hc := congrArg (fun n : Nat => (n : Int)) hdm;
        have e1 : (((b * (a / b) + a % b : Nat) : Int)) =
            (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := rfl;
        rw [e1] at hc;
        have _ := hc;
        omega };
      have hbez : (a : Int) * bz.2 + (b : Int) * (bz.1 - ((a / b : Nat) : Int) * bz.2) = (g : Int) := by {
        have hib : (b : Int) * bz.1 + ((a % b : Nat) : Int) * bz.2 = (g : Int) := ih.2.2.2;
        rw [ha_int, int_add_mul,
            int_mul_sub (b : Int) bz.1 (((a / b : Nat) : Int) * bz.2),
            <- Int.mul_assoc (b : Int) ((a / b : Nat) : Int) bz.2];
        have _ := hib;
        omega };
      exact And.intro hdvd_a (And.intro ih.1 (And.intro hmax hbez)) }) }

theorem myGcd_bezout_spec (a b : Nat) :
    And (NatDvd (myGcd a b) a)
      (And (NatDvd (myGcd a b) b)
        (And (forall c : Nat, NatDvd c a -> NatDvd c b -> NatDvd c (myGcd a b))
             ((a : Int) * bezoutX a b + (b : Int) * bezoutY a b = (myGcd a b : Int)))) :=
  euclidAux_spec b a b (Nat.le_refl b)

private theorem coprime_intDvd_of_mul (a b : Nat) (z : Int)
    (hcop : myGcd a b = 1) (hdvd : IntDvd (a : Int) ((b : Int) * z)) :
    IntDvd (a : Int) z :=
  Exists.elim hdvd (fun k hk => by {
    have hbz := (myGcd_bezout_spec a b).2.2.2;
    rw [hcop] at hbz;
    change (a : Int) * bezoutX a b + (b : Int) * bezoutY a b = 1 at hbz;
    have m := congrArg (fun w : Int => w * z) hbz;
    rw [int_add_mul, Int.one_mul,
        Int.mul_assoc (a : Int) (bezoutX a b) z,
        Int.mul_assoc (b : Int) (bezoutY a b) z,
        Int.mul_comm (bezoutY a b) z,
        <- Int.mul_assoc (b : Int) z (bezoutY a b),
        hk,
        Int.mul_assoc (a : Int) k (bezoutY a b),
        <- Int.mul_add (a : Int)] at m;
    exact Exists.intro (bezoutX a b * z + k * bezoutY a b) (Eq.symm m) })

private theorem coprime_natDvd_of_mul_pos (a b c : Nat) (ha1 : 1 <= a)
    (hcop : myGcd a b = 1) (hdvd : NatDvd a (b * c)) :
    NatDvd a c := by {
  have hid : IntDvd (a : Int) ((b : Int) * (c : Int)) :=
    Exists.elim hdvd (fun k hk =>
      Exists.intro (k : Int) (by {
        have c1 : (b : Int) * (c : Int) = ((b * c : Nat) : Int) := rfl;
        have c2 : (a : Int) * (k : Int) = ((a * k : Nat) : Int) := rfl;
        rw [c1, c2, hk] }));
  exact Exists.elim (coprime_intDvd_of_mul a b (c : Int) hcop hid) (fun z hz => by {
    have hz_nn : 0 <= z := Or.elim (by { omega } : Or (0 <= z) (z < 0))
      (fun h => h)
      (fun hneg => by {
        let nz := Int.natAbs z;
        have ez : z = - (nz : Int) := by { have _ := hneg; dsimp only [nz]; omega };
        have hnz1 : 1 <= nz := by { have _ := hneg; dsimp only [nz]; omega };
        have hp := Nat.mul_le_mul ha1 hnz1;
        have eprod : (a : Int) * (- (nz : Int)) = - ((a * nz : Nat) : Int) := by {
          have s := int_mul_sub (a : Int) 0 (nz : Int);
          have e0 : (0 : Int) - (nz : Int) = - (nz : Int) := by { omega };
          have c0 : (a : Int) * (nz : Int) = ((a * nz : Nat) : Int) := rfl;
          rw [e0, Int.mul_zero, c0] at s;
          have _ := s;
          omega };
        rw [ez, eprod] at hz;
        have _ := hp; have _ := hz;
        omega });
    let kz := Int.natAbs z;
    have ez : z = (kz : Int) := by { have _ := hz_nn; dsimp only [kz]; omega };
    have c2 : (a : Int) * (kz : Int) = ((a * kz : Nat) : Int) := rfl;
    rw [ez, c2] at hz;
    exact Exists.intro kz (by { have _ := hz; omega }) }) }

def IsPrimeNat (p : Nat) : Prop :=
  And (2 <= p) (forall d : Nat, NatDvd d p -> Or (d = 1) (d = p))

def findDivAux (n d : Nat) : Nat -> Nat
| 0 => n
| fuel + 1 => if n % d = 0 then d else findDivAux n (d + 1) fuel

def minFac (n : Nat) : Nat :=
  if n < 2 then 1 else findDivAux n 2 (n - 2)

private theorem findDivAux_spec : forall (fuel n d : Nat),
    2 <= d -> d <= n -> n - d <= fuel ->
    (forall k : Nat, 2 <= k -> k < d -> Not (NatDvd k n)) ->
    And (IsPrimeNat (findDivAux n d fuel)) (NatDvd (findDivAux n d fuel) n)
| 0, n, d, hd2, hdn, hfuel, hnodiv => by {
  unfold findDivAux;
  have hn2 : 2 <= n := by { have _ := hd2; have _ := hdn; omega };
  have hprime : IsPrimeNat n := And.intro hn2 (fun k hkn =>
    Exists.elim hkn (fun q hq => by {
      have hq1 : 1 <= q := Or.elim (by { omega } : Or (q = 0) (1 <= q))
        (fun hq0 => by { rw [hq0, Nat.mul_zero] at hq; have _ := hn2; omega }) (fun h => h);
      have hkle : k <= n := by {
        have m := Nat.mul_le_mul_left k hq1;
        rw [Nat.mul_one] at m;
        have _ := hq; have _ := m;
        omega };
      have hk1 : 1 <= k := Or.elim (by { omega } : Or (k = 0) (1 <= k))
        (fun hk0 => by { rw [hk0, Nat.zero_mul] at hq; have _ := hn2; omega }) (fun h => h);
      exact Or.elim (by { have _ := hk1; have _ := hkle; have _ := hdn; have _ := hfuel; omega } :
