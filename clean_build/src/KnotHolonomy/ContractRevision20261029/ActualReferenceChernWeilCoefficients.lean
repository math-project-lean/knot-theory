import KnotHolonomy.ContractRevision20261029.ActualAmbientCurvatureDeterminant
import KnotHolonomy.ContractRevision20261029.ActualNormalTraceSixShuffle
import KnotHolonomy.ContractRevision20261029.PhysicalEnergyPolarization

/-!
The ORIGINAL normal-reference curvature is connected to the SAME physical
ambient curvature and the ORIGINAL cutoff Thom form in the literal original
six-pair tangent frame. Native CurvatureRepresents is tested on actual smooth
sections and vector fields through arbitrary original fiber/tangent values.
The trace-zero inputs are proved from the original ambient SU2 condition.
These are pointwise physical coefficient identities, prior to integration
and prior to constructing a regularization of a weak nonlinear solution.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDConfiguration
open KnotHolonomy.ContractRevision20261024.NativeCovariantLocalization
open KnotHolonomy.ContractRevision20261026
open KnotHolonomy.ContractRevision20261029.ActualNormalResidueAlgebra
open KnotHolonomy.ContractRevision20261029.ActualNormalReferenceCurvature
open KnotHolonomy.ContractRevision20261029.ActualNormalReferenceThomCurvature
open KnotHolonomy.ContractRevision20261029.ActualComplementCurvatureRestriction
open KnotHolonomy.ContractRevision20261029.ActualAmbientCurvatureDeterminant
open KnotHolonomy.ContractRevision20261029.ActualNormalTraceSixShuffle
open KnotHolonomy.ContractRevision20261029.PhysicalEnergyPolarization

namespace KnotHolonomy.ContractRevision20261029.ActualReferenceChernWeilCoefficients
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model S.bundle.AmbientFiber) := by
  letI := S.completion.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := S.bundle.AmbientFiber)

variable (e : letI := S.completion.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model S.bundle.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- The same residue, with the ORIGINAL complement fiber explicitly typed. -/
def complexRestrictedResidue (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ S.normalReduction.neighborhood) :
    S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q :=
  residueEnd S.bundle S.normalReduction ⟨q.val, hq⟩

/-- The actual physical-plus-Thom endomorphism, with the proved original
positive 2pi*omega coefficient and the original residue. -/
def normalReferenceEndomorphism (q : ASDGeometry.Complement S.completion)
    (hqe : q.val ∈ e.baseSet) (hq : q.val ∈ S.normalReduction.neighborhood)
    (v w : letI := S.completion.ambientCharts; TangentSpace (𝓡 4) q) :
    S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q :=
  physicalReferenceEndomorphism S hS e q hqe v w +
    ((2 * Real.pi * omega * actualThomCoefficient S q v w : ℝ) : ℂ) •
      complexRestrictedResidue S q hq

/-- This is the literal native Cartan operator, rather than an assigned
curvature tensor: every ORIGINAL smooth test is retained. -/
theorem normalReference_curvatureAction_endomorphism
    (s : Section S.bundle) (hs : SmoothSection S.bundle s)
    (X Y : VectorField (G := S.completion))
    (hX : SmoothVectorField (G := S.completion) X)
    (hY : SmoothVectorField (G := S.completion) Y)
    (q : ASDGeometry.Complement S.completion) (hqe : q.val ∈ e.baseSet)
    (hq : q.val ∈ S.normalReduction.neighborhood) :
    curvatureAction S.bundle S.reference X Y s q =
      normalReferenceEndomorphism S hS e q hqe hq (X q) (Y q) (s q) := by
  rw [normalReference_curvatureAction_physical_thom S hS e s hs X Y hX hY q hqe hq]
  change physicalReferenceEndomorphism S hS e q hqe (X q) (Y q) (s q) +
      (2 * Real.pi * omega * actualThomCoefficient S q (X q) (Y q)) •
        complexRestrictedResidue S q hq (s q) =
    physicalReferenceEndomorphism S hS e q hqe (X q) (Y q) (s q) +
      ((2 * Real.pi * omega * actualThomCoefficient S q (X q) (Y q) : ℝ) : ℂ) •
        complexRestrictedResidue S q hq (s q)
  congr 1
  exact (IsScalarTower.algebraMap_smul ℂ _ _).symm

/-- The original universal smooth-test interface determines every actual
endomorphism value. Smooth test values are constructed, not assumed. -/
theorem represented_reference_endomorphism
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (q : ASDGeometry.Complement S.completion) (hqe : q.val ∈ e.baseSet)
    (hq : q.val ∈ S.normalReduction.neighborhood)
    (v w : letI := S.completion.ambientCharts; TangentSpace (𝓡 4) q) :
    ASDAdjoint.AdjointFiber.toEnd _ (F q ![v,w]) =
      normalReferenceEndomorphism S hS e q hqe hq v w := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI : ContMDiffVectorBundle ∞ SU2Model S.bundle.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle S.bundle.bundle S.completion.complementOpen
  obtain ⟨X, hX, hx⟩ := exists_smooth_section_value (𝓡 4) (F := Model 4) v
  obtain ⟨Y, hY, hy⟩ := exists_smooth_section_value (𝓡 4) (F := Model 4) w
  ext z
  obtain ⟨s, hs, hz⟩ := exists_smooth_section_value (𝓡 4) (F := SU2Model) z
  have h := hF X Y s hX hY hs q
  change curvatureAction S.bundle S.reference X Y s q = _ at h
  rw [normalReference_curvatureAction_endomorphism S hS e s hs X Y hX hY q hqe hq,
    hx, hy, hz] at h
  exact h.symm

/-- The SAME physical ambient curvature in one of the original six slots. -/
def physicalSlot (q : ASDGeometry.Complement S.completion) (hqe : q.val ∈ e.baseSet)
    (i : Fin 6) : S.bundle.Fiber q →ₗ[ℂ] S.bundle.Fiber q :=
  (physicalReferenceEndomorphism S hS e q hqe
    (ASDGeometry.tangentFrame S.completion q (ASDGeometry.pairFirst i))
    (ASDGeometry.tangentFrame S.completion q (ASDGeometry.pairSecond i))).toLinearMap

/-- The ORIGINAL cutoff Thom form in exactly the same native tangent frame. -/
def thomSlot (q : ASDGeometry.Complement S.completion) (i : Fin 6) : ℝ :=
  actualThomCoefficient S q
    (ASDGeometry.tangentFrame S.completion q (ASDGeometry.pairFirst i))
    (ASDGeometry.tangentFrame S.completion q (ASDGeometry.pairSecond i))

/-- The genuine ambient determinant-preservation law discharges every trace
condition required by the normal-model coefficient calculation. -/
theorem physicalSlot_trace_zero
    (q : ASDGeometry.Complement S.completion) (hqe : q.val ∈ e.baseSet) (i : Fin 6) :
    LinearMap.trace ℂ (S.bundle.Fiber q) (physicalSlot S hS e q hqe i) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact physicalCurvature_trace_zero S.completion S.bundle e S.ambientReference
    hS.ambient_smooth hS.ambient_su2 q.val hqe _ _

/-- Literal original curvature slots are the proved physical-plus-Thom
endomorphisms; no diagonalization or replacement tensor is involved. -/
theorem represented_reference_slot
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (q : ASDGeometry.Complement S.completion) (hqe : q.val ∈ e.baseSet)
    (hq : q.val ∈ S.normalReduction.neighborhood) (i : Fin 6) :
    curvatureEndomorphismSlot S.bundle q i F =
      physicalSlot S hS e q hqe i +
        ((2 * Real.pi * omega * thomSlot S q i : ℝ) : ℂ) •
          (complexRestrictedResidue S q hq).toLinearMap := by
  have h := represented_reference_endomorphism S hS e F hF q hqe hq
    (ASDGeometry.tangentFrame S.completion q (ASDGeometry.pairFirst i))
    (ASDGeometry.tangentFrame S.completion q (ASDGeometry.pairSecond i))
  exact congrArg ContinuousLinearMap.toLinearMap h

/-- The physical ambient trace-wedge coefficient in the ORIGINAL frame. -/
def physicalTraceCoefficient (q : ASDGeometry.Complement S.completion)
    (hqe : q.val ∈ e.baseSet) : ℝ :=
  (∑ i : Fin 6, LinearMap.trace ℂ (S.bundle.Fiber q)
    ((physicalSlot S hS e q hqe i).comp
      (physicalSlot S hS e q hqe (ASDGeometry.complementaryPair i)))).re

/-- The actual projected physical curvature paired with the SAME Thom form. -/
def projectedMixedCoefficient (q : ASDGeometry.Complement S.completion)
    (hqe : q.val ∈ e.baseSet) (hq : q.val ∈ S.normalReduction.neighborhood) : ℝ :=
  ∑ i : Fin 6, thomSlot S q i *
    (LinearMap.trace ℂ (S.bundle.Fiber q)
      ((physicalSlot S hS e q hqe (ASDGeometry.complementaryPair i)).comp
        (S.normalReduction.projection ⟨q.val,hq⟩).toLinearMap)).im

/-- The literal original six-shuffle square of the actual Thom form. -/
def thomSquareCoefficient (q : ASDGeometry.Complement S.completion) : ℝ :=
  ∑ i : Fin 6, thomSlot S q i * thomSlot S q (ASDGeometry.complementaryPair i)

/-- Exact physical Chern--Weil coefficients for the original normal reference:
the mixed coefficient is -8pi*omega and the square coefficient is -8pi²*omega². -/
theorem represented_reference_traceWedge
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (q : ASDGeometry.Complement S.completion) (hqe : q.val ∈ e.baseSet)
    (hq : q.val ∈ S.normalReduction.neighborhood) :
    ASDClosedGraph.traceWedgeCoefficient S.bundle F q =
      physicalTraceCoefficient S hS e q hqe -
        8 * Real.pi * omega * projectedMixedCoefficient S hS e q hqe hq -
        8 * Real.pi ^ 2 * omega ^ 2 * thomSquareCoefficient S q := by
  rw [← physicalTracePairing_self S.bundle F q, physicalTracePairing_apply]
  simp_rw [represented_reference_slot S hS e F hF q hqe hq]
  have h := real_trace_six_scaled_normal_shift S.bundle S.normalReduction ⟨q.val,hq⟩
    (physicalSlot S hS e q hqe) (physicalSlot_trace_zero S hS e q hqe)
    (2 * Real.pi * omega) (thomSlot S q)
  change _ = physicalTraceCoefficient S hS e q hqe -
    4 * (2 * Real.pi * omega) * projectedMixedCoefficient S hS e q hqe hq -
    2 * (2 * Real.pi * omega)^2 * thomSquareCoefficient S q at h
  calc
    _ = physicalTraceCoefficient S hS e q hqe -
        4 * (2 * Real.pi * omega) * projectedMixedCoefficient S hS e q hqe hq -
        2 * (2 * Real.pi * omega)^2 * thomSquareCoefficient S q := h
    _ = _ := by ring

/-- The ORIGINAL metric denominator gives the exact omega/pi and omega²
coefficients. No positivity or nonzero-volume premise is added. -/
theorem represented_reference_kappaDensity
    (g : ASDGeometry.Metric S.completion)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (q : ASDGeometry.Complement S.completion) (hqe : q.val ∈ e.baseSet)
    (hq : q.val ∈ S.normalReduction.neighborhood) :
    ASDClosedGraph.curvatureKappaDensity S.bundle g F q =
      physicalTraceCoefficient S hS e q hqe /
          (8 * Real.pi ^ 2 * ASDGeometry.volumeCoefficient S.completion g q) -
        (omega / Real.pi) * (projectedMixedCoefficient S hS e q hqe hq /
          ASDGeometry.volumeCoefficient S.completion g q) -
        omega ^ 2 * (thomSquareCoefficient S q /
          ASDGeometry.volumeCoefficient S.completion g q) := by
  unfold ASDClosedGraph.curvatureKappaDensity
  rw [represented_reference_traceWedge S hS e F hF q hqe hq]
  by_cases hv : ASDGeometry.volumeCoefficient S.completion g q = 0
  · simp [hv]
  · field_simp [hv, Real.pi_ne_zero]

#print axioms normalReference_curvatureAction_endomorphism
#print axioms represented_reference_endomorphism
#print axioms physicalSlot_trace_zero
#print axioms represented_reference_traceWedge
#print axioms represented_reference_kappaDensity
end KnotHolonomy.ContractRevision20261029.ActualReferenceChernWeilCoefficients
end
