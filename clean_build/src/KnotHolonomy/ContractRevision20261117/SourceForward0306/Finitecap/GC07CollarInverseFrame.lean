import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02ActualCapEntireOutputCollar
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
open GC02
variable {E H M F K B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] (J : ModelWithCorners ℝ F K) [TopologicalSpace B] [ChartedSpace K B]
  [IsManifold J ∞ B] [CompactSpace B] [T2Space B]
theorem collar_inverse_frame (C : SignedProductCollarData (M := M) (B := B) I J)
    (z : B × ℝ) (hz : z ∈ C.toProduct.target) (u : F × ℝ) :
    genericSignedCollarTangentProduct I J C.toProduct (C.toProduct.symm z)
      (mfderiv (J.prod 𝓘(ℝ,ℝ)) I C.toProduct.symm z u) = u := by
  let Φ := C.toProduct
  have hq : Φ.symm z ∈ Φ.source := Φ.map_target hz
  have Hf := (C.smooth.contMDiffAt (Φ.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have Hi := (C.smooth_inv.contMDiffAt (Φ.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have H₁ : MDifferentiableAt I J (fun p => (Φ p).1) (Φ.symm z) :=
    (contMDiff_fst.comp_contMDiffOn C.smooth).mdifferentiableOn (by simp) _ hq |>.mdifferentiableAt (Φ.open_source.mem_nhds hq)
  have H₂ : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun p => (Φ p).2) (Φ.symm z) :=
    (contMDiff_snd.comp_contMDiffOn C.smooth).mdifferentiableOn (by simp) _ hq |>.mdifferentiableAt (Φ.open_source.mem_nhds hq)
  have hp : mfderiv I (J.prod 𝓘(ℝ,ℝ)) Φ (Φ.symm z) = genericSignedCollarTangentProduct I J Φ (Φ.symm z) :=
    (H₁.hasMFDerivAt.prodMk H₂.hasMFDerivAt).mfderiv
  have hc := mfderiv_comp z Hf Hi
  have eq : (Φ ∘ (Φ.symm : B × ℝ → M)) =ᶠ[𝓝 z] id := Φ.symm.eventually_left_inverse hz
  rw [eq.mfderiv_eq,mfderiv_id,hp] at hc
  exact (congrArg (fun L => L u) hc).symm
#print axioms collar_inverse_frame
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
