import Mathlib
namespace CichonR45
universe u
variable {M : Type u} [Monoid M]
def Amalgamation (M : Type u) [Monoid M] : Prop :=
  ∀ a b : M, ∃ u v : M, a * u = b * v
noncomputable def leftFactor (A : Amalgamation M) (a b : M) : M :=
  Classical.choose (A a b)
noncomputable def rightFactor (A : Amalgamation M) (a b : M) : M :=
  Classical.choose (Classical.choose_spec (A a b))
theorem factor_eq (A : Amalgamation M) (a b : M) :
    a * leftFactor A a b = b * rightFactor A a b :=
  Classical.choose_spec (Classical.choose_spec (A a b))
noncomputable def stage (e : ℕ → M) (A : Amalgamation M) : ℕ → ℕ → M
  | 0 => fun _ => 1
  | n+1 => fun i =>
      if i ≤ n then
        stage e A n i * leftFactor A
          (stage e A n (Nat.unpair n).1) (e (Nat.unpair n).2)
      else 1
noncomputable def bond (e : ℕ → M) (A : Amalgamation M) (n : ℕ) : M :=
  leftFactor A (stage e A n (Nat.unpair n).1) (e (Nat.unpair n).2)
theorem stage_succ (e : ℕ → M) (A : Amalgamation M) {i n : ℕ}
    (hi : i ≤ n) : stage e A (n+1) i = stage e A n i * bond e A n := by
  simp [stage, hi, bond]
theorem stage_diag (e : ℕ → M) (A : Amalgamation M) (n : ℕ) :
    stage e A n n = 1 := by
  cases n with
  | zero => rfl
  | succ n => simp [stage]
theorem stage_comp (e : ℕ → M) (A : Amalgamation M)
    (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) :
    stage e A k i = stage e A j i * stage e A k j := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    subst j
    have hi : i = 0 := by omega
    subst i
    simp [stage]
  | succ k ih =>
    by_cases h : j ≤ k
    · rw [stage_succ e A (le_trans hij h), stage_succ e A h, ih h, mul_assoc]
    · have hj : j = k + 1 := by omega
      subst j
      rw [stage_diag, mul_one]
theorem universal_factor (e : ℕ → M) (A : Amalgamation M)
    (he : Function.Surjective e) (i : ℕ) (f : M) :
    ∃ j : ℕ, i < j ∧ ∃ v : M, stage e A j i = f * v := by
  obtain ⟨k, hk⟩ := he f
  let n := Nat.pair i k
  have hin : i ≤ n := Nat.left_le_pair i k
  refine ⟨n+1, by omega, rightFactor A (stage e A n i) f, ?_⟩
  rw [stage_succ e A hin]
  have hd : Nat.unpair n = (i,k) := Nat.unpair_pair i k
  simp only [bond, hd, hk]
  exact factor_eq A (stage e A n i) f
theorem exists_universal_system (A : Amalgamation M) (e : ℕ → M)
    (he : Function.Surjective e) :
    ∃ B : ℕ → ℕ → M,
      (∀ i, B i i = 1) ∧
      (∀ i j k, i ≤ j → j ≤ k → B i k = B i j * B j k) ∧
      (∀ i f, ∃ j, i < j ∧ ∃ v, B i j = f * v) := by
  refine ⟨fun i j => stage e A j i, stage_diag e A, ?_, ?_⟩
  · intro i j k hij hjk
    exact stage_comp e A i j k hij hjk
  · intro i f
    exact universal_factor e A he i f
#print axioms exists_universal_system
end CichonR45
