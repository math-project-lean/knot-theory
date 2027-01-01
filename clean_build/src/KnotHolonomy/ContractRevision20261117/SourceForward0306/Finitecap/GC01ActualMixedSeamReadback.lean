import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01SeamToInteriorSmooth
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Mixed seam to original-interior transition uses the actual native collar
forward map and a fixed copy's signed time. The original boundary inverse,
all overlap domains and the exact resulting native map are matched here. -/
theorem actualSeamToInterior_coordinate_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (ε : ℝ) (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
    (H : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) ≃ₜ
      ↥(range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)))
    (hH : ∀ z, (H z).val = γ z.val)
    (hU : IsOpen (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)))
    (he : ∀ z, collarProductHomeomorph (actualBoundary x d n hn) ε γ H z ∈
      subsetBoundary (actualBoundary x d n hn)
        (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)) ↔
      z ∈ boundedHalfBoundary (actualBoundary x d n hn) ε)
    (p : actualBoundary x d n hn) (side : Bool) (q : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    let B := actualBoundary x d n hn
    let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
    let C := collarDoubleEuclideanSeam B U ε hU (collarProductHomeomorph B ε γ H) he p
      (actualBoundaryPartialChart x d n hn p)
    let D := actualDoubleInteriorChart x d n hn side q
    ∀ u ∈ C.target ∩ C.symm ⁻¹' D.source,
      u.1 ∈ (actualBoundaryPartialChart x d n hn p).target ∧
      signedNormal side u.2 ∈ Set.Ico 0 ε ∧
      γ (((actualBoundaryPartialChart x d n hn p).symm u.1).val,signedNormal side u.2) ∈
        (chartAt (EuclideanHalfSpace 4) q).source ∩ Bᶜ ∧
      D (C.symm u) = tangentNormalSplit4 (extChartAt I q
        (γ (((actualBoundaryPartialChart x d n hn p).symm u.1).val,signedNormal side u.2))) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let J := modelWithCornersSelf ℝ ((Fin 3 → ℝ) × ℝ)
  let Jb := modelWithCornersSelf ℝ (Fin 3 → ℝ)
  let K := modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))
  let R := modelWithCornersSelf ℝ ℝ
  let B := actualBoundary x d n hn
  let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
  let bc := actualBoundaryPartialChart x d n hn p
  let C := collarDoubleEuclideanSeam B U ε hU (collarProductHomeomorph B ε γ H) he p bc
  let D := actualDoubleInteriorChart x d n hn side q
  let S := C.target ∩ C.symm ⁻¹' D.source
  let g := fun u : (Fin 3 → ℝ) × ℝ => ((bc.symm u.1).val,signedNormal side u.2)
  dsimp only
  have hd : ∀ u ∈ S, u.1 ∈ bc.target ∧ signedNormal side u.2 ∈ Set.Ico 0 ε ∧
      C.symm u = inclusion B side (γ (g u)) := by
    intro u hu
    have hw : C.symm u ∈ D.source := hu.2
    rw [actualDoubleInteriorChart_source] at hw
    obtain ⟨b,hb,hbEq⟩ := hw
    exact collarDoubleSeam_inverse_on_copy B ε γ H hH hU he p bc side u hu.1 ⟨b,hbEq⟩
  have hq : ∀ u ∈ S, γ (g u) ∈ (chartAt (EuclideanHalfSpace 4) q).source ∩ Bᶜ := by
    intro u hu
    have hw : inclusion B side (γ (g u)) ∈ D.source := by
      rw [← (hd u hu).2.2]; exact hu.2
    rw [actualDoubleInteriorChart_source] at hw
    obtain ⟨b,hb,hbe⟩ := hw
    have heq : b = γ (g u) := (inclusion_eq_iff B side side b (γ (g u))).mp hbe |>.1
    exact heq ▸ hb
  intro u hu
  refine ⟨(hd u hu).1,(hd u hu).2.1,hq u hu,?_⟩
  rw [(hd u hu).2.2]
  exact actualDoubleInteriorChart_forward x d n hn side q (γ (g u)) (hq u hu)

#print axioms actualSeamToInterior_coordinate_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
