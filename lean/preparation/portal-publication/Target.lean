import Mathlib

def wishpoolCliqueUnion {V ι : Type} (f : V → ι) : SimpleGraph V where
  Adj x y := x ≠ y ∧ f x = f y
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro x h
    exact h.1 rfl⟩

noncomputable def wishpoolCNMatrix {V : Type} [Fintype V] (g : SimpleGraph V) :
    Matrix V V ℝ := by
  classical
  exact fun i j => if i = j then 0 else
    ((Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j ∧ g.Adj i k ∧ g.Adj j k)).card : ℝ)

private theorem wishpoolCNMatrixIsHermitian {V : Type} [Fintype V] (g : SimpleGraph V) :
    (wishpoolCNMatrix g).IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext
  intro i j
  simp [wishpoolCNMatrix, eq_comm, and_comm, and_left_comm]

noncomputable def wishpoolCNEnergy {V : Type} [Fintype V] (g : SimpleGraph V) : ℝ := by
  classical
  let spectrum : Multiset ℝ := Finset.univ.val.map
    (RCLike.ofReal ∘ (wishpoolCNMatrixIsHermitian g).eigenvalues)
  exact (spectrum.map abs).sum

def wishpool_target_prop : Prop :=
  ∀ (V ι : Type) [Fintype V] (f : V → ι),
    wishpoolCNEnergy (wishpoolCliqueUnion f) ≤ wishpoolCNEnergy (⊤ : SimpleGraph V)
