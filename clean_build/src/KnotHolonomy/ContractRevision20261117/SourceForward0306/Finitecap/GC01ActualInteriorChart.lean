import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualInteriorCoordinates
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

theorem actualInteriorChart_target_open (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    IsOpen ((extChartAt I p).target ∩ {z : EuclideanSpace ℝ (Fin 4) | 0 < z.ofLp 0}) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  have he : (extChartAt I p).target ∩ {z : EuclideanSpace ℝ (Fin 4) | 0 < z.ofLp 0} =
      I.symm ⁻¹' (chartAt (EuclideanHalfSpace 4) p).target ∩
        {z : EuclideanSpace ℝ (Fin 4) | 0 < z.ofLp 0} := by
    ext z
    constructor
    · intro hz; exact ⟨hz.1.2,hz.2⟩
    · intro hz
      have hp : 0 < z.ofLp 0 := hz.2
      refine ⟨⟨?_,hz.1⟩,hz.2⟩
      change 0 ≤ z.ofLp 0
      exact hp.le
  dsimp only
  rw [he]
  exact ((chartAt (EuclideanHalfSpace 4) p).open_target.preimage I.continuous_symm).inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 4)).continuous)

/-- The original chart restricted to the original interior is a genuine
homeomorphism onto an OPEN Euclidean-four chart target. -/
def actualInteriorChartHomeomorph (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ↥((chartAt (EuclideanHalfSpace 4) p).source ∩ (actualBoundary x d n hn)ᶜ) ≃ₜ
      ↥((extChartAt I p).target ∩ {z : EuclideanSpace ℝ (Fin 4) | 0 < z.ofLp 0}) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let S := (chartAt (EuclideanHalfSpace 4) p).source ∩ (actualBoundary x d n hn)ᶜ
  let T := (extChartAt I p).target ∩ {z : EuclideanSpace ℝ (Fin 4) | 0 < z.ofLp 0}
  have hes : ∀ b ∈ S, b ∈ (extChartAt I p).source := by
    intro b hb
    simpa only [extChartAt,OpenPartialHomeomorph.extend_source] using hb.1
  have hf : ∀ b ∈ S, extChartAt I p b ∈ T := by
    intro b hb
    exact ⟨(extChartAt I p).map_source (hes b hb),
      (actualChart_interior_iff_normal_positive x d n hn p b hb.1).mp hb.2⟩
  have hg : ∀ z ∈ T, (extChartAt I p).symm z ∈ S := by
    intro z hz
    exact ⟨(chartAt (EuclideanHalfSpace 4) p).symm.map_source hz.1.2,
      actualChart_positive_inverse_interior x d n hn p z hz.1 hz.2⟩
  refine {
    toFun := fun b => ⟨extChartAt I p b.val,hf b.val b.property⟩
    invFun := fun z => ⟨(extChartAt I p).symm z.val,hg z.val z.property⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro b; apply Subtype.ext; exact (extChartAt I p).left_inv (hes b.val b.property)
  · intro z; apply Subtype.ext; exact (extChartAt I p).right_inv z.property.1
  · have hc : Continuous (fun b : S => extChartAt I p b.val) :=
      (contMDiffOn_extChartAt (I := I) (n := ∞) (x := p)).continuousOn.comp_continuous
        continuous_subtype_val (fun b => b.property.1)
    exact hc.subtype_mk _
  · have hc : Continuous (fun z : T => (extChartAt I p).symm z.val) :=
      (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).continuousOn.comp_continuous
        continuous_subtype_val (fun z => z.property.1)
    exact hc.subtype_mk _

#print axioms actualInteriorChart_target_open
#print axioms actualInteriorChartHomeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
