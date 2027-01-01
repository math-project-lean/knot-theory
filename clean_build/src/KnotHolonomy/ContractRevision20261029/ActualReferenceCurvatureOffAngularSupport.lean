import KnotHolonomy.ContractRevision20261029.ActualPhysicalFourFormNormalization
import KnotHolonomy.ContractRevision20261029.ActualAngularSupportThomGluing

/-!
Outside the closure of the ORIGINAL angular form's actual nonzero locus,
the SAME singular reference is locally the genuine restriction of physical
Abar. Native covariant locality gives equality of the full Cartan curvatures,
including the bracket, without assigning a curvature tensor or assuming an
ambient extension of the original smooth complement tests.

The resulting original kappa density is the actual physical Chern--Weil
four-form with its unchanged signed metric-volume denominator. These are
pointwise exterior-region identities, before any noncompact integration.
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
open KnotHolonomy.ContractRevision20261029.ActualNormalReferenceDifference
open KnotHolonomy.ContractRevision20261029.ActualNormalReferenceCurvature
open KnotHolonomy.ContractRevision20261029.ActualComplementCurvatureRestriction
open KnotHolonomy.ContractRevision20261029.ActualReferenceChernWeilCoefficients
open KnotHolonomy.ContractRevision20261029.ActualPhysicalFourFormNormalization
open KnotHolonomy.ContractRevision20261029.ActualAngularSupportThomGluing
open KnotHolonomy.ContractRevision20261029.PhysicalEnergyPolarization

namespace KnotHolonomy.ContractRevision20261029.ActualReferenceCurvatureOffAngularSupport
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The exact original reference equation, on arbitrary actual smooth
complement sections, whenever its actual angular covector vanishes. -/
theorem reference_eq_restricted_of_angular_zero
    (s : Section S.bundle) (hs : SmoothSection S.bundle s)
    (q : ASDGeometry.Complement S.completion) (hzero : S.angularForm q = 0) :
    S.reference.val.val s q = (restrictedReference S hS).val.val s q := by
  ext v
  have h := normalReference_all_sections S.completion S.bundle S.normalReduction omega
    S.angularForm S.ambientReference S.reference hS.normalReference s hs q v
  simpa only [restrictedReference_native, hzero, ContinuousLinearMap.zero_apply,
    mul_zero, zero_smul, dite_eq_ite, ite_self, sub_zero] using h

/-- Equality of the actual angular germs implies equality of the full native
curvature. All original smooth section and vector-field tests are retained. -/
theorem curvatureAction_eq_restricted_of_angular_zero_germ
    (s : Section S.bundle) (hs : SmoothSection S.bundle s)
    (X Y : VectorField (G := S.completion))
    (hX : SmoothVectorField (G := S.completion) X)
    (hY : SmoothVectorField (G := S.completion) Y)
    (q : ASDGeometry.Complement S.completion)
    (hzero : ∀ᶠ p in 𝓝 q, S.angularForm p = 0) :
    curvatureAction S.bundle S.reference X Y s q =
      curvatureAction S.bundle (restrictedReference S hS) X Y s q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have he (Z : VectorField (G := S.completion)) :
      ∀ᶠ p in 𝓝 q, S.reference.val.val s p (Z p) =
        (restrictedReference S hS).val.val s p (Z p) := by
    filter_upwards [hzero] with p hp
    exact congrArg (fun L => L (Z p))
      (reference_eq_restricted_of_angular_zero S hS s hs p hp)
  have hAsX := covariant_along_smooth S S.reference.val s hs X hX
  have hAsY := covariant_along_smooth S S.reference.val s hs Y hY
  have hBsX := covariant_along_smooth S (restrictedReference S hS).val s hs X hX
  have hBsY := covariant_along_smooth S (restrictedReference S hS).val s hs Y hY
  have hdX := (restrictedReference S hS).val.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hAsX.mdifferentiable (by simp) q) (hBsX.mdifferentiable (by simp) q)
    Filter.univ_mem (he X)
  have hdY := (restrictedReference S hS).val.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hAsY.mdifferentiable (by simp) q) (hBsY.mdifferentiable (by simp) q)
    Filter.univ_mem (he Y)
  unfold curvatureAction
  rw [reference_eq_restricted_of_angular_zero S hS _ hAsY q hzero.self_of_nhds,
    reference_eq_restricted_of_angular_zero S hS _ hAsX q hzero.self_of_nhds,
    reference_eq_restricted_of_angular_zero S hS s hs q hzero.self_of_nhds,
    hdY, hdX]

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model S.bundle.AmbientFiber) := by
  letI := S.completion.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := S.bundle.AmbientFiber)

variable (e : letI := S.completion.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model S.bundle.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- The zero germ is derived from the literal angular support. There is no
added regularity, compact-support or separation assumption on the Raw data. -/
theorem reference_curvatureAction_off_angularSupport
    (s : Section S.bundle) (hs : SmoothSection S.bundle s)
    (X Y : VectorField (G := S.completion))
    (hX : SmoothVectorField (G := S.completion) X)
    (hY : SmoothVectorField (G := S.completion) Y)
    (q : ASDGeometry.Complement S.completion) (hqe : q.val ∈ e.baseSet)
    (hq : q.val ∉ closure (angularAmbientSupport S)) :
    curvatureAction S.bundle S.reference X Y s q =
      physicalReferenceEndomorphism S hS e q hqe (X q) (Y q) (s q) := by
  rw [curvatureAction_eq_restricted_of_angular_zero_germ S hS s hs X Y hX hY q
    (angularForm_zero_germ_off_support S q hq)]
  exact restrictedReference_curvatureAction_physical S hS e s hs X Y hX hY q hqe

/-- Every original represented reference-curvature value agrees with the
actual physical endomorphism on the whole exterior of the actual support. -/
theorem represented_reference_endomorphism_off_angularSupport
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (q : ASDGeometry.Complement S.completion) (hqe : q.val ∈ e.baseSet)
    (hq : q.val ∉ closure (angularAmbientSupport S))
    (v w : letI := S.completion.ambientCharts; TangentSpace (𝓡 4) q) :
    ASDAdjoint.AdjointFiber.toEnd _ (F q ![v,w]) =
      physicalReferenceEndomorphism S hS e q hqe v w := by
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
  rw [reference_curvatureAction_off_angularSupport S hS e s hs X Y hX hY q hqe hq,
    hx, hy, hz] at h
  exact h.symm

/-- The original six-pair trace coefficient, with its literal pair order. -/
theorem represented_reference_traceWedge_off_angularSupport
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (q : ASDGeometry.Complement S.completion) (hqe : q.val ∈ e.baseSet)
    (hq : q.val ∉ closure (angularAmbientSupport S)) :
    ASDClosedGraph.traceWedgeCoefficient S.bundle F q = physicalTraceCoefficient S hS e q hqe := by
  have hslot (i : Fin 6) : curvatureEndomorphismSlot S.bundle q i F =
      physicalSlot S hS e q hqe i :=
    congrArg ContinuousLinearMap.toLinearMap
      (represented_reference_endomorphism_off_angularSupport S hS e F hF q hqe hq
        (ASDGeometry.tangentFrame S.completion q (ASDGeometry.pairFirst i))
        (ASDGeometry.tangentFrame S.completion q (ASDGeometry.pairSecond i)))
  rw [← physicalTracePairing_self S.bundle F q, physicalTracePairing_apply]
  simp_rw [hslot]
  rfl

/-- The exterior-region kappa density is exactly the SAME actual physical
four-form divided by the ORIGINAL signed metric volume. -/
theorem represented_reference_kappa_off_angularSupport
    (g : ASDGeometry.Metric S.completion)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (q : ASDGeometry.Complement S.completion) (hqe : q.val ∈ e.baseSet)
    (hq : q.val ∉ closure (angularAmbientSupport S)) :
    ASDClosedGraph.curvatureKappaDensity S.bundle g F q =
      physicalC2FourForm S hS q (ASDGeometry.tangentFrame S.completion q) /
        ASDGeometry.volumeCoefficient S.completion g q := by
  rw [physicalC2FourForm_normalized S hS e g q hqe]
  unfold ASDClosedGraph.curvatureKappaDensity
  rw [represented_reference_traceWedge_off_angularSupport S hS e F hF q hqe hq]

#print axioms curvatureAction_eq_restricted_of_angular_zero_germ
#print axioms reference_curvatureAction_off_angularSupport
#print axioms represented_reference_endomorphism_off_angularSupport
#print axioms represented_reference_kappa_off_angularSupport
end KnotHolonomy.ContractRevision20261029.ActualReferenceCurvatureOffAngularSupport
end
