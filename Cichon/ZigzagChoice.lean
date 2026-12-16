import Cichon.Universal

/-! R46: actual infinite choice of compatible alternating factorizations.
No fixed sequence of zigzag witnesses is assumed. -/
namespace CichonR45
universe u
variable {M : Type u} [Monoid M]
structure ZigState (M : Type u) where
  a : ℕ
  b : ℕ
  v : M

structure ZigStep (B : ℕ → ℕ → M) (z : ZigState M) where
  next : ZigState M
  w : M
  a_lt : z.a < next.a
  b_lt : z.b < next.b
  left_eq : B z.b next.b = z.v * w
  right_eq : B z.a next.a = w * next.v

noncomputable def chooseZigStep (B : ℕ → ℕ → M)
    (E : ∀ i f, ∃ j, i < j ∧ ∃ v, B i j = f*v)
    (z : ZigState M) : ZigStep B z :=
  Classical.choice (by
    obtain ⟨b, hb, w, hw⟩ := E z.b z.v
    obtain ⟨a, ha, v, hv⟩ := E z.a w
    exact ⟨⟨⟨a,b,v⟩, w, ha, hb, hw, hv⟩⟩)

noncomputable def zigStates (B : ℕ → ℕ → M)
    (E : ∀ i f, ∃ j, i < j ∧ ∃ v, B i j = f*v)
    (z : ZigState M) : ℕ → ZigState M
  | 0 => z
  | n+1 => (chooseZigStep B E (zigStates B E z n)).next

theorem exists_zigzag (B : ℕ → ℕ → M)
    (E : ∀ i f, ∃ j, i < j ∧ ∃ v, B i j = f*v)
    (N m : ℕ) (p : M) :
    ∃ (a b : ℕ → ℕ) (v w : ℕ → M),
      b 0 = m ∧ B N (a 0) = p * v 0 ∧ N < a 0 ∧
      StrictMono a ∧ StrictMono b ∧
      (∀ i, B (b i) (b (i+1)) = v i * w i) ∧
      (∀ i, B (a i) (a (i+1)) = w i * v (i+1)) := by
  obtain ⟨n, hn, v0, hv0⟩ := E N p
  let z : ZigState M := ⟨n,m,v0⟩
  let s := zigStates B E z
  let a := fun i => (s i).a
  let b := fun i => (s i).b
  let v := fun i => (s i).v
  let w := fun i => (chooseZigStep B E (s i)).w
  refine ⟨a,b,v,w,rfl,hv0,hn,?_,?_,?_,?_⟩
  · apply strictMono_nat_of_lt_succ
    intro i
    exact (chooseZigStep B E (s i)).a_lt
  · apply strictMono_nat_of_lt_succ
    intro i
    exact (chooseZigStep B E (s i)).b_lt
  · intro i
    exact (chooseZigStep B E (s i)).left_eq
  · intro i
    exact (chooseZigStep B E (s i)).right_eq

#print axioms exists_zigzag
end CichonR45
