-- trureturing-ref: cf59d12d48c3dfc41703c315576472a1da5125da
import Target
import D5.S3.Combinatorics.Graph.CommonNeighborhood.CliqueUnionEnergy

open D5.S3.Combinatorics.Graph.CommonNeighborhood
open D5.S3.Combinatorics.Graph.SubgroupGenerating.CyclicExtensionRefutation

private theorem wishpoolCNEnergyEq {V : Type} [Fintype V] (g : SimpleGraph V) :
    wishpoolCNEnergy g = graphEnergy g .commonNeighbour := by
  simp only [wishpoolCNEnergy, graphEnergy, graphSpectrum, sub_zero,
    sourceMatrix, commonNeighbourMatrix, wishpoolCNMatrix]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro V ι finiteV f
  change wishpoolCNEnergy (CliqueUnionEnergy.cliqueUnion f) ≤
    wishpoolCNEnergy (⊤ : SimpleGraph V)
  simp only [wishpoolCNEnergyEq]
  by_cases hV : Nonempty V
  · obtain ⟨v⟩ := hV
    let label : V → Unit := fun _ => ()
    have hComplete : CliqueUnionEnergy.cliqueUnion label = (⊤ : SimpleGraph V) := by
      ext x y
      change (x ≠ y ∧ label x = label y) ↔ x ≠ y
      simp [label]
    have hLabels : Finset.univ.image label = {()} := by
      ext i
      cases i
      exact ⟨fun _ => by simp, fun _ => Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
    have hOne : (Finset.univ.image label).card = 1 := by
      rw [hLabels, Finset.card_singleton]
    have hBenchmark := (CliqueUnionEnergy.result label).2.2.mpr (Or.inl hOne)
    rw [hComplete] at hBenchmark
    rw [hBenchmark]
    exact (CliqueUnionEnergy.result f).2.1
  · have hComplete : CliqueUnionEnergy.cliqueUnion f = (⊤ : SimpleGraph V) := by
      ext x y
      exact (hV ⟨x⟩).elim
    simp [hComplete]
