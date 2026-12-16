import Mathlib
namespace CichonR45
universe u v
structure System (I : Type u) where
  B : ℕ → ℕ → I → I
  diag : ∀ i t, B i i t = t
  comp : ∀ i j k, i ≤ j → j ≤ k → ∀ t, B i k t = B i j (B j k t)
abbrev System.Limit {I : Type u} (S : System I) :=
  {x : ℕ → I // ∀ i j, i ≤ j → x i = S.B i j (x j)}
def System.cofinalLift {I : Type u} (S : System I) (a : ℕ → ℕ)
    (ha : ∀ i, i ≤ a i) (hm : Monotone a) (z : ℕ → I)
    (hz : ∀ i j, i ≤ j → z i = S.B (a i) (a j) (z j)) : S.Limit := by
  refine ⟨fun i => S.B i (a i) (z i), ?_⟩
  intro i j hij
  calc
    S.B i (a i) (z i) = S.B i (a i) (S.B (a i) (a j) (z j)) := by rw [← hz i j hij]
    _ = S.B i (a j) (z j) := (S.comp i (a i) (a j) (ha i) (hm hij) _).symm
    _ = S.B i j (S.B j (a j) (z j)) := S.comp i j (a j) hij (ha j) _
theorem System.cofinalLift_at {I : Type u} (S : System I) (a : ℕ → ℕ)
    (ha : ∀ i, i ≤ a i) (hm : Monotone a) (z : ℕ → I)
    (hz : ∀ i j, i ≤ j → z i = S.B (a i) (a j) (z j)) (i : ℕ) :
    (S.cofinalLift a ha hm z hz).val (a i) = z i := by
  change S.B (a i) (a (a i)) (z (a i)) = z i
  exact (hz i (a i) (ha i)).symm
theorem System.cofinal_ext {I : Type u} (S : System I) (a : ℕ → ℕ)
    (ha : ∀ i, i ≤ a i) (x y : S.Limit)
    (h : ∀ i, x.val (a i) = y.val (a i)) : x = y := by
  apply Subtype.ext
  funext i
  calc
    x.val i = S.B i (a i) (x.val (a i)) := x.property i (a i) (ha i)
    _ = S.B i (a i) (y.val (a i)) := congrArg (S.B i (a i)) (h i)
    _ = y.val i := (y.property i (a i) (ha i)).symm
theorem System.compat_of_adjacent {I : Type u} (S : System I)
    (a : ℕ → ℕ) (hm : Monotone a) (z : ℕ → I)
    (hz : ∀ i, z i = S.B (a i) (a (i+1)) (z (i+1))) :
    ∀ i j, i ≤ j → z i = S.B (a i) (a j) (z j) := by
  intro i j hij
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact (S.diag _ _).symm
  | succ j ih =>
    by_cases h : i ≤ j
    · calc
        z i = S.B (a i) (a j) (z j) := ih h
        _ = S.B (a i) (a j) (S.B (a j) (a (j+1)) (z (j+1))) :=
          congrArg (S.B (a i) (a j)) (hz j)
        _ = S.B (a i) (a (j+1)) (z (j+1)) :=
          (S.comp (a i) (a j) (a (j+1)) (hm h) (hm (Nat.le_succ j)) _).symm
    · have hi : i = j+1 := by omega
      subst i
      exact (S.diag _ _).symm
theorem System.zigzag {I : Type u} (S : System I)
    (a b : ℕ → ℕ) (ha : ∀ i, i ≤ a i) (hb : ∀ i, i ≤ b i)
    (ham : Monotone a) (hbm : Monotone b) (v w : ℕ → I → I)
    (hs : ∀ i t, w i (v (i+1) t) = S.B (a i) (a (i+1)) t)
    (ht : ∀ i t, v i (w i t) = S.B (b i) (b (i+1)) t) :
    ∃ h k : S.Limit → S.Limit,
      (∀ i x, (h x).val (b i) = v i (x.val (a i))) ∧
      (∀ i x, (k x).val (a i) = w i (x.val (b (i+1)))) ∧
      Function.LeftInverse k h ∧ Function.RightInverse k h := by
  have hv (x : S.Limit) : ∀ i,
      v i (x.val (a i)) = S.B (b i) (b (i+1)) (v (i+1) (x.val (a (i+1)))) := by
    intro i
    rw [← ht, hs]
    exact congrArg (v i) (x.property (a i) (a (i+1)) (ham (Nat.le_succ i)))
  have hw (x : S.Limit) : ∀ i,
      w i (x.val (b (i+1))) = S.B (a i) (a (i+1)) (w (i+1) (x.val (b (i+2)))) := by
    intro i
    rw [← hs, ht]
    exact congrArg (w i) (x.property (b (i+1)) (b (i+2)) (hbm (Nat.le_succ (i+1))))
  let h (x : S.Limit) : S.Limit := S.cofinalLift b hb hbm
    (fun i => v i (x.val (a i))) (S.compat_of_adjacent b hbm _ (hv x))
  let k (x : S.Limit) : S.Limit := S.cofinalLift a ha ham
    (fun i => w i (x.val (b (i+1)))) (S.compat_of_adjacent a ham _ (hw x))
  have hh (i : ℕ) (x : S.Limit) : (h x).val (b i) = v i (x.val (a i)) :=
    S.cofinalLift_at b hb hbm _ _ i
  have hk (i : ℕ) (x : S.Limit) : (k x).val (a i) = w i (x.val (b (i+1))) :=
    S.cofinalLift_at a ha ham _ _ i
  refine ⟨h, k, hh, hk, ?_, ?_⟩
  · intro x
    apply S.cofinal_ext a ha
    intro i
    rw [hk, hh, hs]
    exact (x.property (a i) (a (i+1)) (ham (Nat.le_succ i))).symm
  · intro x
    apply S.cofinal_ext b hb
    intro i
    rw [hh, hk, ht]
    exact (x.property (b i) (b (i+1)) (hbm (Nat.le_succ i))).symm
theorem System.continuous_coord {I : Type u} [TopologicalSpace I]
    (S : System I) (i : ℕ) : Continuous (fun x : S.Limit => x.val i) :=
  (continuous_apply i).comp continuous_subtype_val
theorem System.continuous_of_cofinal {I : Type u} [TopologicalSpace I]
    (S : System I) {X : Type v} [TopologicalSpace X]
    (a : ℕ → ℕ) (ha : ∀ i, i ≤ a i)
    (hc : ∀ i j, Continuous (S.B i j)) (f : X → S.Limit)
    (hf : ∀ i, Continuous (fun x => (f x).val (a i))) : Continuous f := by
  have hcoord (i : ℕ) : Continuous (fun x => (f x).val i) := by
    have he : (fun x => (f x).val i) =
        fun x => S.B i (a i) ((f x).val (a i)) := by
      funext x
      exact (f x).property i (a i) (ha i)
    rw [he]
    exact (hc i (a i)).comp (hf i)
  have hval : Continuous (fun x => (f x).val) := continuous_pi hcoord
  exact hval.subtype_mk (fun x => (f x).property)
theorem System.zigzag_homeomorph {I : Type u} [TopologicalSpace I]
    (S : System I) (a b : ℕ → ℕ) (ha : ∀ i, i ≤ a i) (hb : ∀ i, i ≤ b i)
    (ham : Monotone a) (hbm : Monotone b) (v w : ℕ → I → I)
    (hc : ∀ i j, Continuous (S.B i j)) (hv : ∀ i, Continuous (v i))
    (hw : ∀ i, Continuous (w i))
    (hs : ∀ i t, w i (v (i+1) t) = S.B (a i) (a (i+1)) t)
    (ht : ∀ i t, v i (w i t) = S.B (b i) (b (i+1)) t) :
    ∃ h : S.Limit ≃ₜ S.Limit, ∀ i x, (h x).val (b i) = v i (x.val (a i)) := by
  obtain ⟨h, k, hh, hk, hl, hr⟩ := S.zigzag a b ha hb ham hbm v w hs ht
  have hch : Continuous h := by
    apply S.continuous_of_cofinal b hb hc h
    intro i
    have he : (fun x => (h x).val (b i)) = fun x => v i (x.val (a i)) := funext (hh i)
    rw [he]
    exact (hv i).comp (S.continuous_coord (a i))
  have hck : Continuous k := by
    apply S.continuous_of_cofinal a ha hc k
    intro i
    have he : (fun x => (k x).val (a i)) = fun x => w i (x.val (b (i+1))) := funext (hk i)
    rw [he]
    exact (hw i).comp (S.continuous_coord (b (i+1)))
  refine ⟨{ toFun := h, invFun := k, left_inv := hl, right_inv := hr,
            continuous_toFun := hch, continuous_invFun := hck }, ?_⟩
  exact hh
#print axioms System.zigzag_homeomorph
end CichonR45
