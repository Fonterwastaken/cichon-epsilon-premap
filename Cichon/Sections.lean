import Cichon.Inverse
namespace CichonR45
universe u
variable {J : Type u}
def System.sectionCoord (S : System J) (s : ℕ → J → J) (m : ℕ) (t : J) : ℕ → J
  | 0 => S.B 0 m t
  | n+1 => if n+1 ≤ m then S.B (n+1) m t else s n (S.sectionCoord s m t n)
theorem System.sectionCoord_le (S : System J) (s : ℕ → J → J) (m : ℕ)
    (t : J) (i : ℕ) (hi : i ≤ m) : S.sectionCoord s m t i = S.B i m t := by
  cases i with
  | zero => rfl
  | succ i => simp [System.sectionCoord, hi]
theorem System.sectionCoord_adj (S : System J) (s : ℕ → J → J)
    (hs : ∀ n t, S.B n (n+1) (s n t) = t) (m : ℕ) (t : J) (n : ℕ) :
    S.sectionCoord s m t n = S.B n (n+1) (S.sectionCoord s m t (n+1)) := by
  by_cases h : n+1 ≤ m
  · rw [S.sectionCoord_le s m t n (by omega), S.sectionCoord_le s m t (n+1) h]
    exact S.comp n (n+1) m (Nat.le_succ n) h t
  · change S.sectionCoord s m t n =
      S.B n (n+1) (if n+1 ≤ m then S.B (n+1) m t else s n (S.sectionCoord s m t n))
    rw [if_neg h, hs]
def System.section (S : System J) (s : ℕ → J → J)
    (hs : ∀ n t, S.B n (n+1) (s n t) = t) (m : ℕ) (t : J) : S.Limit :=
  ⟨S.sectionCoord s m t, S.compat_of_adjacent id monotone_id _ (S.sectionCoord_adj s hs m t)⟩
theorem System.section_at (S : System J) (s : ℕ → J → J)
    (hs : ∀ n t, S.B n (n+1) (s n t) = t) (m : ℕ) (t : J) :
    (S.section s hs m t).val m = t := by
  change S.sectionCoord s m t m = t
  rw [S.sectionCoord_le s m t m le_rfl, S.diag]
theorem System.section_injective (S : System J) (s : ℕ → J → J)
    (hs : ∀ n t, S.B n (n+1) (s n t) = t) (m : ℕ) :
    Function.Injective (S.section s hs m) := by
  intro t t' h
  have he := congrArg (fun x : S.Limit => x.val m) h
  rwa [S.section_at, S.section_at] at he
theorem System.continuous_section [TopologicalSpace J] (S : System J)
    (s : ℕ → J → J) (hs : ∀ n t, S.B n (n+1) (s n t) = t)
    (hc : ∀ i j, Continuous (S.B i j)) (hsc : ∀ n, Continuous (s n)) (m : ℕ) :
    Continuous (S.section s hs m) := by
  apply S.continuous_of_cofinal id (fun _ => le_rfl) hc
  intro n
  change Continuous (fun t => S.sectionCoord s m t n)
  induction n with
  | zero => exact hc 0 m
  | succ n ih =>
    by_cases h : n+1 ≤ m
    · simp only [System.sectionCoord, if_pos h]
      exact hc (n+1) m
    · simp only [System.sectionCoord, if_neg h]
      exact (hsc n).comp ih
theorem System.section_coherent (S : System J) (s : ℕ → J → J)
    (hs : ∀ n t, S.B n (n+1) (s n t) = t) {l m : ℕ} (hlm : l ≤ m) (t : J) :
    S.section s hs m ((S.section s hs l t).val m) = S.section s hs l t := by
  apply Subtype.ext
  funext n
  let z := S.section s hs l t
  change S.sectionCoord s m (z.val m) n = S.sectionCoord s l t n
  induction n with
  | zero =>
    exact (z.property 0 m (Nat.zero_le m)).symm
  | succ n ih =>
    by_cases h : n+1 ≤ m
    · rw [S.sectionCoord_le s m (z.val m) (n+1) h]
      exact (z.property (n+1) m h).symm
    · have h' : ¬ n+1 ≤ l := by omega
      simp only [System.sectionCoord, if_neg h, if_neg h', ih]
theorem System.isClosed_limit [TopologicalSpace J] [T2Space J] (S : System J)
    (hc : ∀ i j, Continuous (S.B i j)) :
    IsClosed {x : ℕ → J | ∀ i j, i ≤ j → x i = S.B i j (x j)} := by
  have he : {x : ℕ → J | ∀ i j, i ≤ j → x i = S.B i j (x j)} =
      ⋂ (i : ℕ) (j : ℕ) (_ : i ≤ j), {x : ℕ → J | x i = S.B i j (x j)} := by
    ext x
    simp
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) ((hc i j).comp (continuous_apply j))
theorem System.compact_limit [TopologicalSpace J] [T2Space J] [CompactSpace J]
    (S : System J) (hc : ∀ i j, Continuous (S.B i j)) : CompactSpace S.Limit :=
  isCompact_iff_compactSpace.mp (S.isClosed_limit hc).isCompact
#print axioms System.section_coherent
#print axioms System.compact_limit
end CichonR45
