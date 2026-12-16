import Cichon.IntervalAmalgamation
import Cichon.Geometry
import Cichon.ZigzagChoice
namespace CichonR45
variable (C : Submonoid (SplitMap I))
def evalMap (f : C) : I → I := f.val.val
theorem evalMap_continuous (f : C) : Continuous (evalMap C f) := f.val.val.continuous
theorem evalMap_mul (f g : C) (t : I) :
    evalMap C (f*g) t = evalMap C f (evalMap C g t) := rfl
def intervalSystem (B : ℕ → ℕ → C)
    (hd : ∀ i, B i i = 1)
    (hc : ∀ i j k, i ≤ j → j ≤ k → B i k = B i j * B j k) : System I where
  B i j := evalMap C (B i j)
  diag i t := by rw [hd]; rfl
  comp i j k hij hjk t := by rw [hc i j k hij hjk]; rfl

theorem intervalSystem_continuous (B : ℕ → ℕ → C)
    (hd : ∀ i, B i i = 1)
    (hc : ∀ i j k, i ≤ j → j ≤ k → B i k = B i j * B j k) :
    ∀ i j, Continuous ((intervalSystem C B hd hc).B i j) :=
  fun i j => evalMap_continuous C (B i j)

theorem strictMono_ge_id {a : ℕ → ℕ} (h : StrictMono a) : ∀ i, i ≤ a i := by
  intro i
  induction i with
  | zero => omega
  | succ i ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (h (Nat.lt_succ_self i)))

theorem exact_interval_transport (B : ℕ → ℕ → C)
    (hd : ∀ i, B i i = 1)
    (hc : ∀ i j k, i ≤ j → j ≤ k → B i k = B i j * B j k)
    (E : ∀ i f, ∃ j, i < j ∧ ∃ v, B i j = f*v)
    (N m : ℕ) (p : C) :
    ∃ h : (intervalSystem C B hd hc).Limit ≃ₜ (intervalSystem C B hd hc).Limit,
      ∀ x, evalMap C p ((h x).val m) = x.val N := by
  let S := intervalSystem C B hd hc
  obtain ⟨a,b,v,w,hb0,hstart,hN,ha,hb,hleft,hright⟩ := exists_zigzag B E N m p
  have hs : ∀ i t, evalMap C (w i) (evalMap C (v (i+1)) t) = S.B (a i) (a (i+1)) t := by
    intro i t
    change evalMap C (w i) (evalMap C (v (i+1)) t) = evalMap C (B (a i) (a (i+1))) t
    rw [hright]
    rfl
  have ht : ∀ i t, evalMap C (v i) (evalMap C (w i) t) = S.B (b i) (b (i+1)) t := by
    intro i t
    change evalMap C (v i) (evalMap C (w i) t) = evalMap C (B (b i) (b (i+1))) t
    rw [hleft]
    rfl
  obtain ⟨h,hh⟩ := S.zigzag_homeomorph a b (strictMono_ge_id ha) (strictMono_ge_id hb)
    ha.monotone hb.monotone (fun i => evalMap C (v i)) (fun i => evalMap C (w i))
    (intervalSystem_continuous C B hd hc) (fun i => evalMap_continuous C (v i))
    (fun i => evalMap_continuous C (w i)) hs ht
  refine ⟨h,?_⟩
  intro x
  have he := hh 0 x
  rw [hb0] at he
  rw [he, ← evalMap_mul, ← hstart]
  exact (x.property N (a 0) hN.le).symm

theorem interval_sections (B : ℕ → ℕ → C)
    (hd : ∀ i, B i i = 1)
    (hc : ∀ i j k, i ≤ j → j ≤ k → B i k = B i j * B j k) :
    ∃ s : ℕ → C(I,I), ∀ n t, (intervalSystem C B hd hc).B n (n+1) (s n t) = t := by
  have h (n : ℕ) : ∃ s : C(I,I), ∀ t, evalMap C (B n (n+1)) (s t) = t :=
    (B n (n+1)).val.property
  choose s hs using h
  exact ⟨s,hs⟩
#print axioms exact_interval_transport
end CichonR45
