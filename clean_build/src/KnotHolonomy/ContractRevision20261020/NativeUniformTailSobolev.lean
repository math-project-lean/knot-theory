import KnotHolonomy.ContractRevision20261020.NativeUniformEndSideSobolev

/-! Both literal original ends together cover every actual n≥2 time
slab. The two finite constants are selected before every tensor and
every slab, and the right side is the SAME enlarged-slab energy. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeUniformTailSobolev
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PositiveWeightSupply NativeCovariantCalculus NativeTimeSlabCover NativeUniformEndSideSobolev

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeUniformTailMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativeUniformTailBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem nativeActualTimeSlab_tail_cover (n : ℕ) (hn : 2 ≤ n) :
    actualTimeSlab S.completion n ⊆
      {q : ASDGeometry.Complement S.completion |
        q.val ∈ actualEndOpen S.completion false ∧ q ∈ actualTimeSlab S.completion n} ∪
      {q : ASDGeometry.Complement S.completion |
        q.val ∈ actualEndOpen S.completion true ∧ q ∈ actualTimeSlab S.completion n} := by
  intro q hq
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (n : ℝ) ≤ actualAttachedTime d q.val := hq.1
  have hpos : 0 < actualAttachedTime d q.val := by linarith
  obtain ⟨side,p,hp⟩ := exists_actualOpenEnd_of_attachedTime_pos d q.val hpos
  cases side with
  | false => exact Or.inl ⟨⟨p,hp⟩,hq⟩
  | true => exact Or.inr ⟨⟨p,hp⟩,hq⟩

include hS in
/-- One finite original geometric constant works for every actual
smooth tensor of every rank on every n≥2 slab. No end weight, extra
cover lift, spectral conclusion, or Sobolev hypothesis is an input. -/
theorem nativeActualTail_slab_energy_uniform :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (r : ℕ)
      (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) r)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T) (n : ℕ), 2 ≤ n →
      (∫⁻ q in actualTimeSlab S.completion n,
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ ^ (4 : ℕ) ∂S.measure) ≤ C *
      (∫⁻ q in actualExpandedTimeSlab S.completion n,
        (‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ ^ (2 : ℕ) +
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val T hT) q‖ₑ ^ (2 : ℕ)) ∂S.measure) ^ (2 : ℕ) := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨Cf,hCf,hfalse⟩ := nativeActualEndSide_slab_energy_uniform S hS false
  obtain ⟨Ct,hCt,htrue⟩ := nativeActualEndSide_slab_energy_uniform S hS true
  refine ⟨Cf+Ct,ENNReal.add_lt_top.mpr ⟨hCf,hCt⟩,?_⟩
  intro r T hT n hn
  let Uf := {q : ASDGeometry.Complement S.completion |
    q.val ∈ actualEndOpen S.completion false ∧ q ∈ actualTimeSlab S.completion n}
  let Ut := {q : ASDGeometry.Complement S.completion |
    q.val ∈ actualEndOpen S.completion true ∧ q ∈ actualTimeSlab S.completion n}
  let f (q : ASDGeometry.Complement S.completion) : ℝ≥0∞ :=
    ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
      (fun _ => 1) T q‖ₑ ^ (4 : ℕ)
  let E : ℝ≥0∞ := ∫⁻ q in actualExpandedTimeSlab S.completion n,
    (‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
      (fun _ => 1) T q‖ₑ ^ (2 : ℕ) +
    ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
      (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val T hT) q‖ₑ ^ (2 : ℕ)) ∂S.measure
  calc
    _ ≤ ∫⁻ q in Uf ∪ Ut, f q ∂S.measure := lintegral_mono_set (nativeActualTimeSlab_tail_cover S n hn)
    _ ≤ (∫⁻ q in Uf, f q ∂S.measure)+(∫⁻ q in Ut, f q ∂S.measure) := lintegral_union_le f Uf Ut
    _ ≤ Cf*E ^ (2 : ℕ)+Ct*E ^ (2 : ℕ) :=
      add_le_add (hfalse r T hT n hn) (htrue r T hT n hn)
    _ = _ := (add_mul Cf Ct (E ^ (2 : ℕ))).symm

end KnotHolonomy.ContractRevision20261020.NativeUniformTailSobolev
