import KnotHolonomy.Dots.Development.FlatCorrespondence.CocycleCoverTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementDeRhamReconstruction
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarMeridianIdentification
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import KnotHolonomy.ProofExecution20261020.Task0505MeridionalRadialLongitude

/-! Actual transported positive meridian period.
The local arguments use the two actual bundle lifts, never continuity of the
set-theoretic reference-path choice. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle MeasureTheory
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Unknotting.DiagramEquivalence
namespace KnotHolonomy.ProofExecution20261020.Task0505MeridionalRadialPeriod
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

local instance (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

section PathGerms
variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup X b →* SU2) (q : ι → X → su2)
  (hs : ∀ i j, IsLocallyConstant
    (fun x : ↥((adjointBundleCore C p ρ).baseSet i ∩
      (adjointBundleCore C p ρ).baseSet j) =>
      primitiveShift (adjointBundleCore C p ρ) q i j x.val))

private def primitiveAlong {a z : X} (γ : Path a z) (t : unitInterval) : su2 :=
  q (C.indexAt (γ t)) (γ t) +
    discreteBundleValue (adjointPrimitiveCore C p ρ q hs)
      (discretePathLift (adjointPrimitiveCore C p ρ q hs) γ 0 t)

private def principalAlong {a z : X} (γ : Path a z) (u : SU2)
    (t : unitInterval) : SU2 :=
  show SU2 from (bundlePathLift C p ρ γ u t).snd

/-- Pointwise affine cancellation for the SAME primitive-cover path lift. -/
private theorem primitiveAlong_chart {a z : X} (γ : Path a z)
    (t : unitInterval) (i : ι) :
    (adjointBundleCore C p ρ).coordChange (C.indexAt (γ t)) i (γ t)
      (primitiveAlong C p ρ q hs γ t) = q i (γ t) +
        (((adjointPrimitiveCore C p ρ q hs).localTriv i
          (discretePathLift (adjointPrimitiveCore C p ρ q hs) γ 0 t)).2).value := by
  let T := adjointPrimitiveCore C p ρ q hs
  let e := discretePathLift T γ 0 t
  have he : e.proj = γ t := discretePathLift_projection T γ 0 t
  change (adjointBundleCore C p ρ).coordChange (C.indexAt (γ t)) i (γ t)
      (q (C.indexAt (γ t)) (γ t) + discreteBundleValue T e) =
    q i (γ t) +
      ((adjointBundleCore C p ρ).coordChange (C.indexAt e.proj) i e.proj
        (discreteBundleValue T e) -
        (q i e.proj - (adjointBundleCore C p ρ).coordChange
          (C.indexAt e.proj) i e.proj (q (C.indexAt e.proj) e.proj)))
  rw [he, map_add]
  abel

/-- The primitive-cover correction is locally constant along the ACTUAL lift. -/
private theorem primitiveAlong_coordinate_germ {a z : X} (γ : Path a z)
    (t : unitInterval) (i : ι) (ht : γ t ∈ C.baseSet i) :
    (fun s => (adjointBundleCore C p ρ).coordChange
      (C.indexAt (γ s)) i (γ s) (primitiveAlong C p ρ q hs γ s)) =ᶠ[𝓝 t]
    (fun s => q i (γ s) +
      (((adjointPrimitiveCore C p ρ q hs).localTriv i
        (discretePathLift (adjointPrimitiveCore C p ρ q hs) γ 0 t)).2).value) := by
  let T := adjointPrimitiveCore C p ρ q hs
  have ht' : (discretePathLift T γ 0 t).proj ∈ T.baseSet i := by
    change (discretePathLift T γ 0 t).proj ∈ C.baseSet i
    rw [discretePathLift_projection]
    exact ht
  filter_upwards [discreteCurve_local_germ T (discretePathLift T γ 0)
    (discretePathLift T γ 0).continuous t i ht'] with s hsi
  rw [primitiveAlong_chart C p ρ q hs γ s i, hsi]

/-- Inverse principal transport and the native coordinate change cancel.
This is pointwise algebra, so no smoothness of a distinguished path frame occurs. -/
private theorem inverse_principal_chart {a z : X} (γ : Path a z) (u : SU2)
    (s : unitInterval) (i : ι) (v : su2) :
    adjointLinear (principalAlong C p ρ γ u s)⁻¹ v =
      adjointLinear
        ((show SU2 from ((representationBundleCore C p ρ).localTriv i
          (bundlePathLift C p ρ γ u s)).2)⁻¹)
        ((adjointBundleCore C p ρ).coordChange (C.indexAt (γ s)) i (γ s) v) := by
  change adjointLinear (principalAlong C p ρ γ u s)⁻¹ v =
    adjointLinear
      ((representationTransition C p ρ (C.indexAt (γ s)) i (γ s) *
        principalAlong C p ρ γ u s)⁻¹)
      (adjointLinear (representationTransition C p ρ (C.indexAt (γ s)) i (γ s)) v)
  rw [mul_inv_rev, adjointLinear_mul, Module.End.mul_apply,
    adjointLinear_inv_apply_cancel]

/-- The genuine combined driver has an ordinary smooth local expression q_i+c_i.
Both constant germs come from actual lifts, not from a global correction section. -/
private theorem pulled_primitive_germ {a z : X} (γ : Path a z) (u : SU2)
    (t : unitInterval) (i : ι) (ht : γ t ∈ C.baseSet i) :
    (fun s => adjointLinear (principalAlong C p ρ γ u s)⁻¹
      (primitiveAlong C p ρ q hs γ s)) =ᶠ[𝓝 t]
    (fun s => adjointLinear
      ((show SU2 from ((representationBundleCore C p ρ).localTriv i
        (bundlePathLift C p ρ γ u t)).2)⁻¹)
      (q i (γ s) +
        (((adjointPrimitiveCore C p ρ q hs).localTriv i
          (discretePathLift (adjointPrimitiveCore C p ρ q hs) γ 0 t)).2).value)) := by
  filter_upwards [primitiveAlong_coordinate_germ C p ρ q hs γ t i ht,
    bundlePathLift_locally_parallel C p ρ γ u t i ht] with s hq hk
  rw [inverse_principal_chart C p ρ γ u s i, hq, hk]

/-- The derivative integrand has the SAME constant local principal factor. -/
private theorem pulled_form_germ {a z : X} (γ : Path a z) (u : SU2)
    (f : unitInterval → su2) (t : unitInterval) (i : ι)
    (ht : γ t ∈ C.baseSet i) :
    (fun s => adjointLinear (principalAlong C p ρ γ u s)⁻¹ (f s)) =ᶠ[𝓝 t]
    (fun s => adjointLinear
      ((show SU2 from ((representationBundleCore C p ρ).localTriv i
        (bundlePathLift C p ρ γ u t)).2)⁻¹)
      ((adjointBundleCore C p ρ).coordChange (C.indexAt (γ s)) i (γ s) (f s))) := by
  filter_upwards [bundlePathLift_locally_parallel C p ρ γ u t i ht] with s hk
  rw [inverse_principal_chart C p ρ γ u s i, hk]

end PathGerms

private def intervalClamp (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _)⟩

private theorem intervalClamp_coe (t : unitInterval) : intervalClamp (t : ℝ) = t := by
  apply Subtype.ext
  simp only [intervalClamp, min_eq_right t.property.2, max_eq_right t.property.1]

private theorem intervalClamp_continuous : Continuous intervalClamp :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private def intervalExtend (f : unitInterval → ℝ) (x : ℝ) : ℝ := f (intervalClamp x)

/-- A local ordinary C∞ primitive on each actual path interval suffices for FTC.
The local functions are constructed below from the actual two-lift germs. -/
private theorem integral_of_local_primitives (f h : unitInterval → ℝ)
    (hloc : ∀ t : unitInterval, ∃ F : ℝ → ℝ,
      ContDiffAt ℝ ∞ F (t : ℝ) ∧
      f =ᶠ[𝓝 t] (fun s => F (s : ℝ)) ∧
      h =ᶠ[𝓝 t] (fun s => deriv F (s : ℝ))) :
    ∫ t : unitInterval, h t
      ∂(Measure.comap ((↑) : unitInterval → ℝ) (volume : Measure ℝ)) = f 1 - f 0 := by
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨F, hF, hfg, _⟩ := hloc t
    exact (hF.continuousAt.comp (f := ((↑) : unitInterval → ℝ))
      continuous_subtype_val.continuousAt).congr_of_eventuallyEq hfg
  have hh : Continuous h := by
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨F, hF, _, hhg⟩ := hloc t
    have hd : ContinuousAt (deriv F) (t : ℝ) :=
      (hF.derivWithin (m := 0) (by simp)).continuousAt
    exact (hd.comp (f := ((↑) : unitInterval → ℝ))
      continuous_subtype_val.continuousAt).congr_of_eventuallyEq hhg
  have hfe : Continuous (intervalExtend f) := hf.comp intervalClamp_continuous
  have hhe : Continuous (intervalExtend h) := hh.comp intervalClamp_continuous
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (intervalExtend f) (intervalExtend h x) x := by
    intro x hx
    let t : unitInterval := ⟨x, hx.1.le, hx.2.le⟩
    obtain ⟨F, hF, hfg, hhg⟩ := hloc t
    have hct : intervalClamp x = t := by
      exact intervalClamp_coe t
    have hfg' : intervalExtend f =ᶠ[𝓝 x] F := by
      have hctend : Tendsto intervalClamp (𝓝 x) (𝓝 t) := by
        rw [← hct]
        exact intervalClamp_continuous.continuousAt
      have h := hfg.comp_tendsto hctend
      filter_upwards [h, isOpen_Ioo.mem_nhds hx] with y hy hyI
      have hcy : (intervalClamp y : ℝ) = y := by
        simp only [intervalClamp, min_eq_right hyI.2.le, max_eq_right hyI.1.le]
      simpa only [intervalExtend, Function.comp_apply, hcy] using hy
    have hvalue : intervalExtend h x = deriv F x := by
      simpa only [intervalExtend, hct] using hhg.self_of_nhds
    rw [hvalue]
    exact ((hF.differentiableAt (by simp)).hasDerivAt).congr_of_eventuallyEq hfg'
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (0 : ℝ) ≤ 1 by norm_num) hfe.continuousOn hd (hhe.intervalIntegrable 0 1)
  calc
    ∫ t : unitInterval, h t
        ∂(Measure.comap ((↑) : unitInterval → ℝ) (volume : Measure ℝ)) =
        ∫ t : unitInterval, intervalExtend h (t : ℝ)
          ∂(Measure.comap ((↑) : unitInterval → ℝ) (volume : Measure ℝ)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t => by
        change h t = h (intervalClamp (t : ℝ))
        rw [intervalClamp_coe])
    _ = ∫ t in Icc (0 : ℝ) 1, intervalExtend h t :=
      integral_subtype_comap measurableSet_Icc _
    _ = ∫ t in (0 : ℝ)..1, intervalExtend h t := by
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
    _ = intervalExtend f 1 - intervalExtend f 0 := hFTC
    _ = f 1 - f 0 := by
      change f (intervalClamp (1 : ℝ)) - f (intervalClamp (0 : ℝ)) = _
      rw [show intervalClamp (1 : ℝ) = (1 : unitInterval) from intervalClamp_coe 1,
        show intervalClamp (0 : ℝ) = (0 : unitInterval) from intervalClamp_coe 0]

section ComplementPrimitives
variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup (Complement K) b →* SU2)
  (α : complementClosedOneForms K b p ρ)

private theorem local_primitive_smooth (i x : Complement K)
    (hx : x ∈ (complementSimplyConnectedOpenCover K).baseSet i) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, su2) ∞
      (complementPrimitiveFunction K b p ρ i α.val) x := by
  let hB := complementCoordinateForm_contDiffOn_of_smoothHom K b p ρ α.val α.val.contMDiff
  have hc := complementNativeClosed_coordinateSymmetry K b p ρ α.val hB
    ((nativeSmoothOneForm_evaluation_contMDiff α.val).mdifferentiable (by simp))
    (complementClosedOneForm_native_closed K b p ρ α)
  exact complementPrimitiveFunction_contMDiffAt K b p ρ i α.val (hB i) (hc i) hx

private theorem local_primitive_derivative (i x : Complement K)
    (hx : x ∈ (complementSimplyConnectedOpenCover K).baseSet i) :
    mvfderiv (𝓡 3) (complementPrimitiveFunction K b p ρ i α.val) x =
      ((complementAdjointBundleCore K b p ρ).coordChange
        ((complementSimplyConnectedOpenCover K).indexAt x) i x).comp (α.val x) := by
  let hB := complementCoordinateForm_contDiffOn_of_smoothHom K b p ρ α.val α.val.contMDiff
  have hc := complementNativeClosed_coordinateSymmetry K b p ρ α.val hB
    ((nativeSmoothOneForm_evaluation_contMDiff α.val).mdifferentiable (by simp))
    (complementClosedOneForm_native_closed K b p ρ α)
  apply primitive_coordinate_derivative (complementAdjointBundleCore K b p ρ)
    (fun j k _ hjk => adjointTransition_eventually_eq _ p ρ j k hjk)
    i (complementPrimitiveFunction K b p ρ i α.val) hx
    ((local_primitive_smooth K b p ρ α i x hx).mdifferentiableAt (by simp)) (α.val x)
  exact complementPrimitiveSection_covariantDerivative K b p ρ i α.val
    ((hB i).differentiableOn (by simp)) (hc i) hx

private theorem derivative_along_real_curve
    (f : Complement K → su2) (Γ : ℝ → Complement K) (x : ℝ)
    (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, su2) ∞ f (Γ x))
    (hΓ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ Γ x) :
    HasDerivAt (fun r => f (Γ r))
      (mvfderiv (𝓡 3) f (Γ x)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) Γ x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm 1))) x := by
  have hd := ((hf.comp x hΓ).contDiffAt).differentiableAt (by simp)
  have he := mvfderiv_comp_apply_of_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) x
    (hf.mdifferentiableAt (by simp)) (hΓ.mdifferentiableAt (by simp)) rfl
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm 1)
  have hv : deriv (fun r => f (Γ r)) x =
      mvfderiv (𝓡 3) f (Γ x)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) Γ x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm 1)) := by
    simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      fderiv_apply_one_eq_deriv, Function.comp_def] using he
  rw [← hv]
  exact hd.hasDerivAt

/-- Actual scalar covariant FTC for the SAME native closed form and the two
actual lifts. The local ordinary primitives are constructed, not assumed. -/
private theorem circle_pulled_primitive_integral
    (Φ : ContMDiffMap (𝓡 1) (𝓡 3) Circle (Complement K) ∞)
    (u : SU2) (ell : Module.Dual ℝ su2) :
    let C := complementSimplyConnectedOpenCover K
    let q := fun i => complementPrimitiveFunction K b p ρ i α.val
    let hs := complementClosedOneForm_shift K b p ρ α
    let γ := positiveLoop.map Φ.contMDiff.continuous
    let Γ := fun r : ℝ => Φ (Circle.exp (2 * Real.pi * r))
    let v := fun t : unitInterval => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) Γ (t : ℝ)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (t : ℝ)).symm 1)
    ∫ t : unitInterval,
        ell (adjointLinear (principalAlong C p ρ γ u t)⁻¹ (α.val (γ t) (v t)))
        ∂(Measure.comap ((↑) : unitInterval → ℝ) (volume : Measure ℝ)) =
      ell (adjointLinear (principalAlong C p ρ γ u 1)⁻¹
        (primitiveAlong C p ρ q hs γ 1)) -
      ell (adjointLinear (principalAlong C p ρ γ u 0)⁻¹
        (primitiveAlong C p ρ q hs γ 0)) := by
  dsimp only
  let C := complementSimplyConnectedOpenCover K
  let q := fun i => complementPrimitiveFunction K b p ρ i α.val
  let hs := complementClosedOneForm_shift K b p ρ α
  let γ := positiveLoop.map Φ.contMDiff.continuous
  let Γ := fun r : ℝ => Φ (Circle.exp (2 * Real.pi * r))
  let v := fun t : unitInterval => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) Γ (t : ℝ)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (t : ℝ)).symm 1)
  let f := fun t => ell (adjointLinear (principalAlong C p ρ γ u t)⁻¹
    (primitiveAlong C p ρ q hs γ t))
  let h := fun t => ell (adjointLinear (principalAlong C p ρ γ u t)⁻¹ (α.val (γ t) (v t)))
  change ∫ t : unitInterval, h t
    ∂(Measure.comap ((↑) : unitInterval → ℝ) (volume : Measure ℝ)) = f 1 - f 0
  apply integral_of_local_primitives f h
  intro t
  let i := C.indexAt (γ t)
  have ht : γ t ∈ C.baseSet i := C.mem_baseSet_at (γ t)
  let k : SU2 := show SU2 from
    ((representationBundleCore C p ρ).localTriv i (bundlePathLift C p ρ γ u t)).2
  let c : su2 := (((adjointPrimitiveCore C p ρ q hs).localTriv i
    (discretePathLift (adjointPrimitiveCore C p ρ q hs) γ 0 t)).2).value
  let H : su2 →L[ℝ] ℝ := (ell.comp (adjointLinear k⁻¹)).toContinuousLinearMap
  let F := fun r : ℝ => H (q i (Γ r) + c)
  have hΓ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ Γ :=
    Φ.contMDiff.comp (contMDiff_circleExp.comp
      ((contMDiff_const.mul contMDiff_id) :
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r : ℝ => 2 * Real.pi * r)))
  have hq : ContMDiffAt (𝓡 3) 𝓘(ℝ, su2) ∞ (q i) (Γ (t : ℝ)) :=
    local_primitive_smooth K b p ρ α i (γ t) ht
  have hF : ContDiffAt ℝ ∞ F (t : ℝ) :=
    H.contDiff.contDiffAt.comp (t : ℝ)
      (((hq.comp (t : ℝ) hΓ.contMDiffAt).contDiffAt).add contDiffAt_const)
  refine ⟨F, hF, ?_, ?_⟩
  · filter_upwards [pulled_primitive_germ C p ρ q hs γ u t i ht] with s hsg
    change ell (adjointLinear (principalAlong C p ρ γ u s)⁻¹
      (primitiveAlong C p ρ q hs γ s)) = H (q i (Γ (s : ℝ)) + c)
    rw [hsg]
    rfl
  · have hmem : ∀ᶠ s in 𝓝 t, γ s ∈ C.baseSet i :=
      γ.continuous.continuousAt.preimage_mem_nhds ((C.isOpen_baseSet i).mem_nhds ht)
    filter_upwards [pulled_form_germ C p ρ γ u
      (fun s => α.val (γ s) (v s)) t i ht, hmem] with s hsg hsi
    have hqi := local_primitive_smooth K b p ρ α i (γ s) hsi
    have hd := (H.hasFDerivAt).comp_hasDerivAt (s : ℝ)
      ((derivative_along_real_curve K (q i) Γ (s : ℝ)
        hqi hΓ.contMDiffAt).add_const c)
    have hqd := local_primitive_derivative K b p ρ α i (γ s) hsi
    change mvfderiv (𝓡 3) (q i) (Γ (s : ℝ)) =
      ((complementAdjointBundleCore K b p ρ).coordChange
        (C.indexAt (γ s)) i (γ s)).comp (α.val (γ s)) at hqd
    rw [hqd] at hd
    have hder : deriv F (s : ℝ) =
        H ((complementAdjointBundleCore K b p ρ).coordChange
          (C.indexAt (γ s)) i (γ s) (α.val (γ s) (v s))) := by
      change HasDerivAt F
        (H ((complementAdjointBundleCore K b p ρ).coordChange
          (C.indexAt (γ s)) i (γ s) (α.val (γ s) (v s)))) (s : ℝ) at hd
      exact hd.deriv
    change ell (adjointLinear (principalAlong C p ρ γ u s)⁻¹
      (α.val (γ s) (v s))) = deriv F (s : ℝ)
    rw [hsg, hder]
    rfl

end ComplementPrimitives

private theorem real_velocity_of_hasDerivAt (f : ℝ → ℝ) {d x : ℝ}
    (hf : HasDerivAt f d x) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm 1) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm d := by
  rw [mfderiv_eq_fderiv, hf.hasFDerivAt.fderiv]
  simp

/-- The positive unitInterval curve has velocity 2π times the actual radian
angular tangent. This identity is proved internally, with the actual tangent spaces. -/
private theorem positive_circle_velocity (K : Representative)
    (Φ : ContMDiffMap (𝓡 1) (𝓡 3) Circle (Complement K) ∞) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun r : ℝ => Φ (Circle.exp (2 * Real.pi * r))) t
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) =
      (2 * Real.pi) • mfderiv (𝓡 1) (𝓡 3) Φ
        (Circle.exp (2 * Real.pi * t))
        (DiagramReparametrization.angularDirection (Circle.exp (2 * Real.pi * t))) := by
  let Γ := fun r : ℝ => Φ (Circle.exp (2 * Real.pi * r))
  let c := Circle.exp (2 * Real.pi * t)
  let v0 := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1
  have hΓ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ Γ :=
    Φ.contMDiff.comp (contMDiff_circleExp.comp
      ((contMDiff_const.mul contMDiff_id) :
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r : ℝ => 2 * Real.pi * r)))
  have ha : HasDerivAt (fun r : ℝ => t + r) 1 0 := (hasDerivAt_id 0).const_add t
  have hs : HasDerivAt (fun r : ℝ => (2 * Real.pi) * r) (2 * Real.pi) 0 := by
    simpa using (hasDerivAt_id 0).const_mul (2 * Real.pi)
  have hshift := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
    (0 : ℝ) (hΓ.mdifferentiable (by simp) t)
    (ha.differentiableAt.mdifferentiableAt) (by simp) v0
  have hshiftv := real_velocity_of_hasDerivAt _ ha
  rw [hshiftv] at hshift
  have hfun : (fun r : ℝ => Γ (t + r)) =
      (fun r : ℝ => Φ (DiagramReparametrization.angularCurve c ((2 * Real.pi) * r))) := by
    funext r
    dsimp only [Γ, c, DiagramReparametrization.angularCurve]
    rw [mul_add, Circle.exp_add]
  have hscaled := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
    (0 : ℝ)
    (((Φ.contMDiff.comp (DiagramReparametrization.angularCurve_contMDiff c)).mdifferentiable
      (by simp)) 0) hs.differentiableAt.mdifferentiableAt (by simp) v0
  have hscalev :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun r : ℝ => (2 * Real.pi) * r) (0 : ℝ) v0 =
        (2 * Real.pi) • v0 := by
    rw [mfderiv_eq_fderiv, hs.hasFDerivAt.fderiv]
    simp [v0, NormedSpace.fromTangentSpace, tangentSpaceCastModel]
    change (2 * Real.pi : ℝ) = (2 * Real.pi) * 1
    exact (mul_one (2 * Real.pi)).symm
  have hangle := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1)
    (0 : ℝ) (Φ.contMDiff.mdifferentiable (by simp) c)
    ((DiagramReparametrization.angularCurve_contMDiff c).mdifferentiable (by simp) 0)
    (DiagramReparametrization.angularCurve_zero c) v0
  rw [hscalev, map_smul, hangle] at hscaled
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) Γ t
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = _
  calc
    _ = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r : ℝ => Γ (t + r)) 0 v0 := hshift.symm
    _ = mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
        (fun r : ℝ => Φ (DiagramReparametrization.angularCurve c ((2 * Real.pi) * r))) 0 v0 := by
      rw [hfun]
      rfl
    _ = _ := hscaled

section
variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup X b →* SU2)
  (q : ι → X → su2)
  (hshift : ∀ i j, IsLocallyConstant
    (fun x : ↥((adjointBundleCore C p ρ).baseSet i ∩
      (adjointBundleCore C p ρ).baseSet j) =>
      primitiveShift (adjointBundleCore C p ρ) q i j x.val))

private theorem scalar_lollipop_primitive_endpoint
    {a : X} (η : Path.Homotopic.Quotient b a)
    (loopClass : Path.Homotopic.Quotient a a) (ell : su2 →ₗ[ℝ] ℝ)
    (hell : ell.comp (adjointLinear (ρ ((η.trans loopClass).trans η.symm))) = ell)
    (q0 : su2) :
    let μ : FundamentalGroup X b := (η.trans loopClass).trans η.symm
    let g : SU2 := representationBaseFrame C p ρ
    ell (framedPrimitiveMonodromy C p ρ q hshift μ 0) =
      ell (adjointLinear (g⁻¹)
        (adjointLinear ((representationTransport ρ (bundlePathFrame C p) η)⁻¹)
          (adjointLinear ((representationTransport ρ (bundlePathFrame C p) loopClass)⁻¹)
            (q0 + primitiveMonodromy C p ρ q hshift loopClass 0) - q0))) := by
  let μ : FundamentalGroup X b := (η.trans loopClass).trans η.symm
  let g : SU2 := representationBaseFrame C p ρ
  let Rη : SU2 := representationTransport ρ (bundlePathFrame C p) η
  let Rc : SU2 := representationTransport ρ (bundlePathFrame C p) loopClass
  let Rμ : SU2 := representationTransport ρ (bundlePathFrame C p) μ
  let L : su2 →ₗ[ℝ] ℝ := ell.comp (adjointLinear (g⁻¹))
  let M : su2 →ₗ[ℝ] ℝ := L.comp (adjointLinear (Rη⁻¹))
  let A := adjointPrimitiveCore C p ρ q hshift
  let tη : su2 := primitiveMonodromy C p ρ q hshift η 0
  let tc : su2 := primitiveMonodromy C p ρ q hshift loopClass 0
  let ti : su2 := primitiveMonodromy C p ρ q hshift η.symm 0
  change ell (framedPrimitiveMonodromy C p ρ q hshift μ 0) =
    M (adjointLinear (Rc⁻¹) (q0 + tc) - q0)

  have hRμ : Rμ = Rη⁻¹ * Rc * Rη := by
    dsimp only [Rμ, Rη, Rc, μ]
    simp only [representationTransport_trans, representationTransport_symm, mul_assoc]

  have hell_apply (v : su2) : ell (adjointLinear (ρ μ) v) = ell v := by
    simpa only [LinearMap.comp_apply] using
      congrArg (fun f : su2 →ₗ[ℝ] ℝ => f v) hell

  have hLμ (v : su2) : L (adjointLinear Rμ v) = L v := by
    change ell (adjointLinear (g⁻¹) (adjointLinear Rμ v)) =
      ell (adjointLinear (g⁻¹) v)
    have h := congrArg ell
      (baseFrame_adjoint_transport C p ρ μ (adjointLinear (g⁻¹) v))
    change ell (adjointLinear (g⁻¹)
        (adjointLinear Rμ (adjointLinear g (adjointLinear (g⁻¹) v)))) =
      ell (adjointLinear (ρ μ) (adjointLinear (g⁻¹) v)) at h
    rw [adjointLinear_apply_inv_cancel] at h
    exact h.trans (hell_apply (adjointLinear (g⁻¹) v))

  have hM (v : su2) : M (adjointLinear Rc v) = M v := by
    change L (adjointLinear (Rη⁻¹) (adjointLinear Rc v)) =
      L (adjointLinear (Rη⁻¹) v)
    have h := hLμ (adjointLinear (Rη⁻¹) v)
    rw [hRμ] at h
    simpa only [adjointLinear_mul, Module.End.mul_apply,
      adjointLinear_apply_inv_cancel] using h

  have hMi (v : su2) : M (adjointLinear (Rc⁻¹) v) = M v := by
    have h := hM (adjointLinear (Rc⁻¹) v)
    rw [adjointLinear_apply_inv_cancel] at h
    exact h.symm

  have hNinv : primitiveMonodromy C p ρ q hshift η.symm tη = 0 := by
    change discreteMonodromyValue A η.symm (discreteMonodromyValue A η 0) = 0
    rw [← discreteMonodromyValue_trans A η η.symm 0,
      Path.Homotopic.Quotient.trans_symm, discreteMonodromyValue_refl]

  have hNμ : primitiveMonodromy C p ρ q hshift μ 0 =
      primitiveMonodromy C p ρ q hshift η.symm
        (primitiveMonodromy C p ρ q hshift loopClass tη) := by
    change discreteMonodromyValue A ((η.trans loopClass).trans η.symm) 0 =
      discreteMonodromyValue A η.symm
        (discreteMonodromyValue A loopClass (discreteMonodromyValue A η 0))
    simp only [discreteMonodromyValue_trans]

  have hinv_aff : primitiveMonodromy C p ρ q hshift η.symm tη =
      adjointLinear (Rη⁻¹) tη + ti := by
    simpa only [representationTransport_symm] using
      (primitiveMonodromy_affine C p ρ q hshift η.symm tη)

  have hcancel : M tη + L ti = 0 := by
    have hsum : adjointLinear (Rη⁻¹) tη + ti = 0 :=
      hinv_aff.symm.trans hNinv
    change L (adjointLinear (Rη⁻¹) tη) + L ti = 0
    simpa only [map_add, map_zero] using congrArg L hsum

  have hcircle : primitiveMonodromy C p ρ q hshift loopClass tη =
      adjointLinear Rc tη + tc :=
    primitiveMonodromy_affine C p ρ q hshift loopClass tη

  have hNμaff : primitiveMonodromy C p ρ q hshift μ 0 =
      adjointLinear (Rη⁻¹) (adjointLinear Rc tη + tc) + ti := by
    calc
      primitiveMonodromy C p ρ q hshift μ 0 =
          primitiveMonodromy C p ρ q hshift η.symm
            (primitiveMonodromy C p ρ q hshift loopClass tη) := hNμ
      _ = adjointLinear (Rη⁻¹)
          (primitiveMonodromy C p ρ q hshift loopClass tη) + ti := by
        simpa only [representationTransport_symm] using
          (primitiveMonodromy_affine C p ρ q hshift η.symm
            (primitiveMonodromy C p ρ q hshift loopClass tη))
      _ = adjointLinear (Rη⁻¹) (adjointLinear Rc tη + tc) + ti := by
        rw [hcircle]

  have hleft : L (primitiveMonodromy C p ρ q hshift μ 0) = M tc := by
    calc
      L (primitiveMonodromy C p ρ q hshift μ 0) =
          L (adjointLinear (Rη⁻¹) (adjointLinear Rc tη + tc) + ti) :=
        congrArg L hNμaff
      _ = M (adjointLinear Rc tη + tc) + L ti := L.map_add _ _
      _ = M tη + M tc + L ti := by rw [map_add, hM]
      _ = M tc := by linarith only [hcancel]

  have hright : M (adjointLinear (Rc⁻¹) (q0 + tc) - q0) = M tc := by
    rw [map_sub, hMi, map_add]
    ring

  calc
    ell (framedPrimitiveMonodromy C p ρ q hshift μ 0) =
        L (primitiveMonodromy C p ρ q hshift μ 0) := by
      simp only [framedPrimitiveMonodromy, map_zero, L, g, LinearMap.comp_apply]
    _ = M tc := hleft
    _ = M (adjointLinear (Rc⁻¹) (q0 + tc) - q0) := hright.symm
end

section Endpoints
variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup X b →* SU2) (q : ι → X → su2)
  (hs : ∀ i j, IsLocallyConstant
    (fun x : ↥((adjointBundleCore C p ρ).baseSet i ∩
      (adjointBundleCore C p ρ).baseSet j) =>
      primitiveShift (adjointBundleCore C p ρ) q i j x.val))

private theorem principalAlong_zero {a z : X} (γ : Path a z) (u : SU2) :
    principalAlong C p ρ γ u 0 = u := by
  change (bundlePathLift C p ρ γ u 0).snd = u
  exact congrArg (fun e : (representationBundleCore C p ρ).TotalSpace =>
    show SU2 from e.snd) (bundlePathLift_zero C p ρ γ u)

private theorem principalAlong_one {a z : X} (γ : Path a z) (u : SU2) :
    principalAlong C p ρ γ u 1 =
      representationTransport ρ (bundlePathFrame C p) (Path.Homotopic.Quotient.mk γ) * u := by
  change representationTransport ρ (bundlePathFrame C p)
    (Path.Homotopic.Quotient.mk (γ.subpath 0 1)) * u = _
  rw [Path.subpath_zero_one, Path.Homotopic.Quotient.mk_cast,
    representationTransport_cast]

private theorem primitiveAlong_zero {a z : X} (γ : Path a z) :
    primitiveAlong C p ρ q hs γ 0 = q (C.indexAt a) a := by
  let T := adjointPrimitiveCore C p ρ q hs
  have h0 : discreteBundleValue T (discretePathLift T γ (0 : su2) 0) = 0 :=
    (congrArg (discreteBundleValue T) (discretePathLift_zero T γ (0 : su2))).trans
      (discreteBundleValue_fiberPoint T a (0 : su2))
  change q (C.indexAt (γ 0)) (γ 0) +
    discreteBundleValue T (discretePathLift T γ (0 : su2) 0) = q (C.indexAt a) a
  simp only [h0, add_zero, γ.source]

private theorem primitiveAlong_one {a z : X} (γ : Path a z) :
    primitiveAlong C p ρ q hs γ 1 = q (C.indexAt z) z +
      primitiveMonodromy C p ρ q hs (Path.Homotopic.Quotient.mk γ) 0 := by
  change q (C.indexAt (γ 1)) (γ 1) +
    discreteBundleValue (adjointPrimitiveCore C p ρ q hs)
      (discretePathLift (adjointPrimitiveCore C p ρ q hs) γ 0 1) = _
  rw [γ.target]
  rfl

private theorem pulled_primitive_endpoints {a : X} (γ : Path a a)
    (u : SU2) (ell : Module.Dual ℝ su2) :
    ell (adjointLinear (principalAlong C p ρ γ u 1)⁻¹
      (primitiveAlong C p ρ q hs γ 1)) -
      ell (adjointLinear (principalAlong C p ρ γ u 0)⁻¹
        (primitiveAlong C p ρ q hs γ 0)) =
    ell (adjointLinear u⁻¹
      (adjointLinear
        (representationTransport ρ (bundlePathFrame C p) (Path.Homotopic.Quotient.mk γ))⁻¹
        (q (C.indexAt a) a + primitiveMonodromy C p ρ q hs (Path.Homotopic.Quotient.mk γ) 0) -
        q (C.indexAt a) a)) := by
  rw [principalAlong_one, principalAlong_zero, primitiveAlong_one, primitiveAlong_zero,
    mul_inv_rev, adjointLinear_mul, Module.End.mul_apply, map_sub, map_sub]

end Endpoints

/-- The same original meridian period at every inner radius and longitude, with
one actual coherent whisker chosen before all invariant linear functionals. -/
theorem original_coherent_radial_transported_period
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ x u, A x u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ x, complementCurvature K A x = 0)
    (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (B : complementOriginalClosedOneForms K A hA)
    (r : ℝ) (hr : 0 < r) (hle : r ≤ collarBaseRadius K) (s : Circle) :
    let ρ := complementFlatHolonomy K A hA hreg hflat b
    let C := complementSimplyConnectedOpenCover K
    let α := (complementClosedReconstruction K A hA hreg hflat b p).symm B
    let μ := collarBasedPositiveMeridian K b p
    let hrR : r < KnotHolonomy.Family.KnotTubularNeighborhood.tubeRadius K := hle.trans_lt (collarBaseRadius_lt_tube K)
    let Phi0 := radialMeridianCircleMap K (collarBaseRadius K)
      (collarBaseRadius_pos K) (collarBaseRadius_lt_tube K) 1
    let Phirs := radialMeridianCircleMap K r hr hrR s
    let γ := positiveLoop.map Phirs.contMDiff.continuous
    let η0 := collarRadialWhisker K b p
    let g := representationBaseFrame C p ρ
    let E := complementAdjointReconstruction K A hA hreg hflat b p
    ∃ delta : Path (Phi0 1) (Phirs 1),
      let η := η0.trans (Path.Homotopic.Quotient.mk delta)
      basedRadialMeridian K b r hr hrR s η = μ ∧
        ∀ ell : Module.Dual ℝ su2,
          ell.comp (adjointLinear (ρ μ)) = ell →
          ell (complementClosedFormCocycle K b p ρ α μ) =
            ∫ t : unitInterval,
              ell (adjointLinear g⁻¹
                (adjointLinear
                  ((representationTransport ρ (bundlePathFrame C p)
                    (η.trans
                      ((Path.Homotopic.Quotient.mk (γ.subpath 0 t)).cast
                        γ.source.symm rfl)))⁻¹)
                  ((E (γ t)).symm
                    (B.val (γ t)
                      ((2 * Real.pi) •
                        mfderiv (𝓡 1) (𝓡 3) Phirs (positiveLoop t)
                          (DiagramReparametrization.angularDirection
                            (positiveLoop t)))))))
              ∂(Measure.comap ((↑) : unitInterval → ℝ) (volume : Measure ℝ)) := by
  dsimp only
  let ρ := complementFlatHolonomy K A hA hreg hflat b
  let C := complementSimplyConnectedOpenCover K
  let α := (complementClosedReconstruction K A hA hreg hflat b p).symm B
  let μ := collarBasedPositiveMeridian K b p
  let hrR : r < KnotHolonomy.Family.KnotTubularNeighborhood.tubeRadius K := hle.trans_lt (collarBaseRadius_lt_tube K)
  let Φ := radialMeridianCircleMap K r hr hrR s
  let γ := positiveLoop.map Φ.contMDiff.continuous
  let η0 := collarRadialWhisker K b p
  let g : SU2 := representationBaseFrame C p ρ
  let E := complementAdjointReconstruction K A hA hreg hflat b p
  obtain ⟨delta, hcoherent⟩ :=
    KnotHolonomy.ProofExecution20261020.Task0505MeridionalRadialLongitude.coherent_based_radial_meridian
      K b p r hr hle s
  let η := η0.trans (Path.Homotopic.Quotient.mk delta)
  refine ⟨delta, hcoherent, ?_⟩
  let q := fun i => complementPrimitiveFunction K b p ρ i α.val
  let hs := complementClosedOneForm_shift K b p ρ α
  let Rη : SU2 := representationTransport ρ (bundlePathFrame C p) η
  let Γ := fun r : ℝ => Φ (Circle.exp (2 * Real.pi * r))
  let v := fun t : unitInterval => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) Γ (t : ℝ)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (t : ℝ)).symm 1)
  intro ell hell
  have hμ : μ = (η.trans (Path.Homotopic.Quotient.mk γ)).trans η.symm := by
    change μ = basedRadialMeridian K b r hr hrR s η
    exact hcoherent.symm
  have hell' : ell.comp
      (adjointLinear (ρ ((η.trans (Path.Homotopic.Quotient.mk γ)).trans η.symm))) = ell := by
    rw [← hμ]
    exact hell
  have hscalar := scalar_lollipop_primitive_endpoint C p ρ q hs η
    (Path.Homotopic.Quotient.mk γ) ell hell' (q (C.indexAt (Φ 1)) (Φ 1))
  have hτ : ell (complementClosedFormCocycle K b p ρ α μ) =
      ell (framedPrimitiveMonodromy C p ρ q hs μ 0) := by
    change ell (primitiveMonodromyCocycle C p ρ q hs μ) = _
    rw [primitiveMonodromyCocycle_apply]
  have hFTC := circle_pulled_primitive_integral K b p ρ α Φ Rη
    (ell.comp (adjointLinear g⁻¹))
  have hends := pulled_primitive_endpoints C p ρ q hs γ Rη
    (ell.comp (adjointLinear g⁻¹))
  have hperiod : ell (complementClosedFormCocycle K b p ρ α μ) =
      ∫ t : unitInterval,
        ell (adjointLinear g⁻¹
          (adjointLinear (principalAlong C p ρ γ Rη t)⁻¹ (α.val (γ t) (v t))))
        ∂(Measure.comap ((↑) : unitInterval → ℝ) (volume : Measure ℝ)) := by
    calc
      _ = ell (framedPrimitiveMonodromy C p ρ q hs μ 0) := hτ
      _ = ell (adjointLinear g⁻¹
          (adjointLinear Rη⁻¹
            (adjointLinear
              (representationTransport ρ (bundlePathFrame C p) (Path.Homotopic.Quotient.mk γ))⁻¹
              (q (C.indexAt (Φ 1)) (Φ 1) +
                primitiveMonodromy C p ρ q hs (Path.Homotopic.Quotient.mk γ) 0) -
              q (C.indexAt (Φ 1)) (Φ 1)))) := by
        simpa only [← hμ] using hscalar
      _ = _ := hends.symm
      _ = _ := hFTC.symm
  have hα (x : Complement K) (w : TangentSpace (𝓡 3) x) :
      α.val x w = (E x).symm (B.val x w) := by
    rfl
  refine hperiod.trans ?_
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t => by
    have hP : principalAlong C p ρ γ Rη t =
        representationTransport ρ (bundlePathFrame C p)
          (η.trans ((Path.Homotopic.Quotient.mk (γ.subpath 0 t)).cast γ.source.symm rfl)) := by
      change representationTransport ρ (bundlePathFrame C p)
          (Path.Homotopic.Quotient.mk (γ.subpath 0 t)) * Rη = _
      rw [representationTransport_trans, representationTransport_cast]
    have hv := positive_circle_velocity K Φ (t : ℝ)
    change ell (adjointLinear g⁻¹
        (adjointLinear (principalAlong C p ρ γ Rη t)⁻¹ (α.val (γ t) (v t)))) = _
    rw [hP, show v t = (2 * Real.pi) • mfderiv (𝓡 1) (𝓡 3) Φ (positiveLoop t)
        (DiagramReparametrization.angularDirection (positiveLoop t)) from hv, hα])

end KnotHolonomy.ProofExecution20261020.Task0505MeridionalRadialPeriod
