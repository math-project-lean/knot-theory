import KnotHolonomy.ProofExecution20261021.Task0304BallSafePositiveNormalCharts
import KnotHolonomy.ProofExecution20261021.Task0304ActualPositiveNormalTransition
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
A SAME-packet comparison of the actual local normal charts selected from one
positive surface cover. LocalNormalChartData is transparent bookkeeping for
the already constructed local charts; it does not take positive normal
transitions, a global frame, a meridian or a filling as an input.
The caller supplies every local geometric premise from the original packet.
No continuity in the centre, global normal trivialization, tube or W is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function Filter
open scoped Manifold ContDiff Topology InnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.Task0304BallSafeNormalTransitions

open KnotHolonomy.Geometry
open SurfaceLocalGeometry
open KnotHolonomy.Unknotting
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open Task0304BallSafeDependentPacket
open Task0304BallSafePositiveNormalCharts
open Task0304ActualPositiveNormalTransition

/-- Literal recentering of the actual surface parameterization. -/
def surfaceParameterization {M : Type u} [TopologicalSpace M] (i : M → SphereChart.E4)
    (d : OpenPartialHomeomorph M Plane) (p : M) : Plane → SphereChart.E4 :=
  fun z => i (d.symm (z + d p))

/-- Literal extension by the fixed, centre-specific normal plane. -/
def ambientParameterization {M : Type u} [TopologicalSpace M] (i : M → SphereChart.E4)
    (d : OpenPartialHomeomorph M Plane) (p : M)
    (N : Plane →L[ℝ] SphereChart.E4) : Plane × Plane → SphereChart.E4 :=
  fun z => surfaceParameterization i d p z.1 + N z.2

/-- Exactly the local geometry selected by the SAME-positive-cover supplier.
The two positive determinants concern actual ambient derivatives. Positive
normal-coordinate transitions are deliberately not fields of this record. -/
structure LocalNormalChartData {M : Type u} [TopologicalSpace M]
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (i : M → SphereChart.E4) (C : Set (OpenPartialHomeomorph M Plane)) (p : M) where
  d : OpenPartialHomeomorph M Plane
  mem_cover : d ∈ C
  mem_source : p ∈ d.source
  tangent_derivative : HasFDerivAt (surfaceParameterization i d p)
    (fderiv ℝ (surfaceParameterization i d p) 0) 0
  tangent_injective : Injective (fderiv ℝ (surfaceParameterization i d p) 0)
  N : Plane →L[ℝ] SphereChart.E4
  normal_injective : Injective N
  orthogonal : ∀ v t, inner ℝ
    ((fderiv ℝ (surfaceParameterization i d p) 0) v) (N t) = 0
  ambient_derivative : HasFDerivAt (ambientParameterization i d p N)
    ((fderiv ℝ (surfaceParameterization i d p) 0).comp
      (ContinuousLinearMap.fst ℝ Plane Plane) +
        N.comp (ContinuousLinearMap.snd ℝ Plane Plane)) (0,0)
  ambient_center_positive : 0 < LinearMap.det
    (e.symm.toContinuousLinearMap.comp
      ((fderiv ℝ (surfaceParameterization i d p) 0).comp
        (ContinuousLinearMap.fst ℝ Plane Plane) +
          N.comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap
  E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane)
  ambient_source : i p ∈ E.source
  center : E (i p) = (0,0)
  inverse_formula : ∀ z, E.symm z = ambientParameterization i d p N z
  target_parameter : ∀ z ∈ E.target, z.1 + d p ∈ d.target
  smooth : ContDiffOn ℝ ∞ E E.source
  inverse_smooth : ContDiffOn ℝ ∞ E.symm E.target
  inverse_positive : ∀ z ∈ E.target,
    0 < LinearMap.det
      (e.symm.toContinuousLinearMap.comp (fderiv ℝ E.symm z)).toLinearMap
  inverse_openEmbedding : _root_.Topology.IsOpenEmbedding
    (fun z : ↥E.target => ambientParameterization i d p N z.val)
  whole_zero : ∀ y ∈ E.source, y ∈ range i ↔ (E y).2 = 0

private theorem chart_zero_section_formula
    {M : Type u} [TopologicalSpace M]
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (i : M → SphereChart.E4) (C : Set (OpenPartialHomeomorph M Plane))
    (p : M) (A : LocalNormalChartData e i C p) (v : Plane) :
    A.E.symm (v,0) = i (A.d.symm (v + A.d p)) := by
  rw [A.inverse_formula]
  simp only [ambientParameterization, surfaceParameterization, map_zero, add_zero]

/-- On each admitted overlap zero section, the literal tangent coordinate
transition is exactly the original surface transition, with translations. -/
private theorem overlap_coordinate_identity
    {M : Type u} [TopologicalSpace M]
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (i : M → SphereChart.E4) (hi : Injective i)
    (C : Set (OpenPartialHomeomorph M Plane))
    (p q : M) (A : LocalNormalChartData e i C p)
    (B : LocalNormalChartData e i C q)
    (v : Plane) (hv : (v,0) ∈ A.E.target)
    (hvB : A.E.symm (v,0) ∈ B.E.source) :
    (B.E (A.E.symm (v,0))).2 = 0 ∧
    v + A.d p ∈ (A.d.symm.trans B.d).source ∧
    (B.E (A.E.symm (v,0))).1 =
      (A.d.symm.trans B.d) (v + A.d p) - B.d q := by
  let y := A.E.symm (v,0)
  have hyRange : y ∈ range i :=
    ⟨A.d.symm (v + A.d p), (chart_zero_section_formula e i C p A v).symm⟩
  have hzero : (B.E y).2 = 0 := (B.whole_zero y hvB).mp hyRange
  have htarget := B.E.map_source hvB
  have hparam := B.target_parameter (B.E y) htarget
  have hpoint : B.d.symm ((B.E y).1 + B.d q) =
      A.d.symm (v + A.d p) := by
    apply hi
    calc
      i (B.d.symm ((B.E y).1 + B.d q)) = B.E.symm (B.E y) := by
        rw [B.inverse_formula]
        simp only [ambientParameterization, surfaceParameterization, hzero, map_zero,
          add_zero]
      _ = y := B.E.left_inv hvB
      _ = i (A.d.symm (v + A.d p)) := chart_zero_section_formula e i C p A v
  have hsrc : A.d.symm (v + A.d p) ∈ B.d.source := by
    rw [← hpoint]
    exact B.d.symm.map_source hparam
  have hcoord : B.d (A.d.symm (v + A.d p)) = (B.E y).1 + B.d q := by
    rw [← hpoint]
    exact B.d.right_inv hparam
  refine ⟨hzero,⟨A.target_parameter (v,0) hv,hsrc⟩,?_⟩
  change (B.E y).1 = B.d (A.d.symm (v + A.d p)) - B.d q
  rw [hcoord, add_sub_cancel_right]


/-- Convert the actual nonzero determinant into its actual derivative equivalence,
then differentiate the actual partial inverse. -/
private theorem inverse_derivative_equivalence
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (z : Plane × Plane) (hz : z ∈ E.target)
    (hSm : ContDiffOn ℝ ∞ E.symm E.target)
    (hPos : 0 < LinearMap.det
      (e.symm.toContinuousLinearMap.comp (fderiv ℝ E.symm z)).toLinearMap) :
    ∃ A : (Plane × Plane) ≃L[ℝ] SphereChart.E4,
      HasFDerivAt E.symm A.toContinuousLinearMap z ∧
      HasFDerivAt E A.symm.toContinuousLinearMap (E.symm z) ∧
      0 < LinearMap.det
        (e.symm.toContinuousLinearMap.comp A.toContinuousLinearMap).toLinearMap := by
  let B : (Plane × Plane) →L[ℝ] SphereChart.E4 := fderiv ℝ E.symm z
  have hDiff : DifferentiableAt ℝ E.symm z :=
    ((hSm z hz).contDiffAt (E.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hDer : HasFDerivAt E.symm B z := hDiff.hasFDerivAt
  let H : (Plane × Plane) →L[ℝ] (Plane × Plane) := e.symm.toContinuousLinearMap.comp B
  have hH : LinearMap.det H.toLinearMap ≠ 0 := hPos.ne'
  let D : (Plane × Plane) ≃L[ℝ] (Plane × Plane) :=
    H.toContinuousLinearEquivOfDetNeZero hH
  let A : (Plane × Plane) ≃L[ℝ] SphereChart.E4 := D.trans e
  have hA : A.toContinuousLinearMap = B := by
    apply ContinuousLinearMap.ext
    intro w
    change e (D w) = B w
    simp only [D, ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply]
    change e (e.symm (B w)) = B w
    exact e.apply_symm_apply (B w)
  have hdA : HasFDerivAt E.symm A.toContinuousLinearMap z := by
    rw [hA]
    exact hDer
  have hx : E.symm z ∈ E.symm.target := by
    change E.symm z ∈ E.source
    exact E.map_target hz
  have hdA' : HasFDerivAt E.symm A.toContinuousLinearMap
      ((E.symm).symm (E.symm z)) := by
    simpa only [OpenPartialHomeomorph.symm_symm, E.right_inv hz] using hdA
  have hInv : HasFDerivAt E A.symm.toContinuousLinearMap (E.symm z) := by
    simpa only [OpenPartialHomeomorph.symm_symm] using
      E.symm.hasFDerivAt_symm (f' := A) hx hdA'
  refine ⟨A,hdA,hInv,?_⟩
  rw [hA]
  exact hPos

/-- Actual derivatives of surface-coordinate transitions are unchanged by the
literal recentering translations used by the normal charts. -/
private theorem translated_surface_transition
    {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold (𝓡 2) ∞ M]
    (d1 d2 : OpenPartialHomeomorph M Plane)
    (hd1 : d1 ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hd2 : d2 ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (a c1 c2 : Plane) (hz : a+c1 ∈ (d1.symm.trans d2).source) :
    HasFDerivAt (fun v : Plane => d2 (d1.symm (v+c1))-c2)
      (fderiv ℝ (d1.symm.trans d2) (a+c1)) a := by
  have hTm : ContMDiffAt (𝓡 2) (𝓡 2) ∞
      (fun z : Plane => d2 (d1.symm z)) (a+c1) :=
    (contMDiffAt_of_mem_maximalAtlas hd2 hz.2).comp (a+c1)
      (contMDiffAt_symm_of_mem_maximalAtlas hd1 hz.1)
  have hTr : ContDiffAt ℝ ∞ (d1.symm.trans d2) (a+c1) := by
    change ContDiffAt ℝ ∞ (fun z : Plane => d2 (d1.symm z)) (a+c1)
    exact hTm.contDiffAt
  have hDer : HasFDerivAt (d1.symm.trans d2)
      (fderiv ℝ (d1.symm.trans d2) (a+c1)) (a+c1) :=
    (hTr.differentiableAt (by simp)).hasFDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq,
    OpenPartialHomeomorph.trans_apply] using
    (hDer.comp a ((hasFDerivAt_id a).add_const c1)).sub_const c2

/-- All hypotheses of the local comparison are supplied by two actual charts
from one positive surface cover. In particular positivity of the normal
derivative is a conclusion, never a geometric input. -/
private theorem actual_overlap_positive
    {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold (𝓡 2) ∞ M]
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (i : M → SphereChart.E4) (hi : Injective i)
    (C : Set (OpenPartialHomeomorph M Plane))
    (hMax : C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hPositive : ∀ d1 ∈ C, ∀ d2 ∈ C,
      ∀ y ∈ (d1.symm.trans d2).source,
        0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap)
    (p q : M) (A : LocalNormalChartData e i C p)
    (B : LocalNormalChartData e i C q)
    (x : SphereChart.E4) (hx : x ∈ range i)
    (hxA : x ∈ A.E.source) (hxB : x ∈ B.E.source) :
    let a := (A.E x).1
    let f : Plane → Plane := fun z => (B.E (A.E.symm (a,z))).2
    0 < LinearMap.det (fderiv ℝ f 0).toLinearMap ∧ f 0 = 0 ∧
      ∃ V : Set Plane, IsOpen V ∧ (0 : Plane) ∈ V ∧
        (∀ z ∈ V, (a,z) ∈ A.E.target ∧ A.E.symm (a,z) ∈ B.E.source) ∧
        ContDiffOn ℝ ∞ f V := by
  let a := (A.E x).1
  let b := (B.E x).1
  have hza : (A.E x).2 = 0 := (A.whole_zero x hxA).mp hx
  have hzb : (B.E x).2 = 0 := (B.whole_zero x hxB).mp hx
  have hca : A.E x = (a,0) := by
    apply Prod.ext
    · rfl
    · exact hza
  have hcb : B.E x = (b,0) := by
    apply Prod.ext
    · rfl
    · exact hzb
  have ha : (a,0) ∈ A.E.target := by
    rw [← hca]
    exact A.E.map_source hxA
  have hb : (b,0) ∈ B.E.target := by
    rw [← hcb]
    exact B.E.map_source hxB
  have hc1 : A.E.symm (a,0) = x := by
    rw [← hca]
    exact A.E.left_inv hxA
  have hc2 : B.E.symm (b,0) = x := by
    rw [← hcb]
    exact B.E.left_inv hxB
  obtain ⟨A1,hD1,_hInv1,hPos1⟩ :=
    inverse_derivative_equivalence e A.E (a,0) ha A.inverse_smooth
      (A.inverse_positive (a,0) ha)
  obtain ⟨A2,_hD2,hInv2,hPos2⟩ :=
    inverse_derivative_equivalence e B.E (b,0) hb B.inverse_smooth
      (B.inverse_positive (b,0) hb)
  have hD2 : HasFDerivAt B.E A2.symm.toContinuousLinearMap x := by
    simpa only [hc2] using hInv2
  let S : Set (Plane × Plane) := A.E.target ∩ A.E.symm ⁻¹' B.E.source
  have hSopen : IsOpen S :=
    A.E.symm.continuousOn.isOpen_inter_preimage A.E.open_target B.E.open_source
  let U : Set Plane := (fun v : Plane => (v,0)) ⁻¹' S
  have hUopen : IsOpen U :=
    hSopen.preimage (continuous_id.prodMk continuous_const)
  have haU : a ∈ U := by
    refine ⟨ha,?_⟩
    change A.E.symm (a,0) ∈ B.E.source
    rw [hc1]
    exact hxB
  have hZero : (fun v : Plane => (B.E (A.E.symm (v,0))).2) =ᶠ[𝓝 a]
      (fun _ : Plane => (0 : Plane)) := by
    filter_upwards [hUopen.mem_nhds haU] with v hv
    exact (overlap_coordinate_identity e i hi C p q A B v hv.1 hv.2).1
  have hCoordinates :
      (fun v : Plane => (B.E (A.E.symm (v,0))).1) =ᶠ[𝓝 a]
        (fun v : Plane => B.d (A.d.symm (v + A.d p)) - B.d q) := by
    filter_upwards [hUopen.mem_nhds haU] with v hv
    exact (overlap_coordinate_identity e i hi C p q A B v hv.1 hv.2).2.2
  have hSurfSource : a + A.d p ∈ (A.d.symm.trans B.d).source :=
    (overlap_coordinate_identity e i hi C p q A B a ha
      (by simpa only [hc1] using hxB)).2.1
  have hDerivSurface := translated_surface_transition A.d B.d
    (hMax A.mem_cover) (hMax B.mem_cover) a (A.d p) (B.d q) hSurfSource
  have hTang : HasFDerivAt (fun v : Plane => (B.E (A.E.symm (v,0))).1)
      (fderiv ℝ (A.d.symm.trans B.d) (a + A.d p)) a :=
    hDerivSurface.congr_of_eventuallyEq hCoordinates
  have hBpos : 0 < LinearMap.det
      (fderiv ℝ (fun v : Plane => (B.E (A.E.symm (v,0))).1) a).toLinearMap := by
    rw [hTang.fderiv]
    exact hPositive A.d A.mem_cover B.d B.mem_cover (a + A.d p) hSurfSource
  obtain ⟨hDer,hNormal,hZeroValue,V,hVopen,hV0,hVdomain,hVsmooth⟩ :=
    actual_positive_normal_transition e A.E B.E a b x ha hxB hc1 hcb
      A.inverse_smooth B.smooth A1 A2 hD1 hD2 hPos1 hPos2 hZero hBpos
  refine ⟨?_,hZeroValue,V,hVopen,hV0,hVdomain,hVsmooth⟩
  rw [hDer.fderiv]
  exact hNormal

/-- For all original broad witnesses and every SAME packet, select actual local
normal charts from one positive cover. Every literal overlap normal-coordinate
transition at a surface point has positive actual derivative and a genuine
smooth open neighborhood. No global normal frame is asserted. -/
theorem ball_safe_packet_actual_positive_normal_transitions
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    ∃ cSigma : ChartedSpace Plane P.Sigma,
      letI : ChartedSpace Plane P.Sigma := cSigma
      ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
        letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
        ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ P.iSigma ∧
        (∀ p : P.Sigma, Injective
          (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) P.iSigma p)) ∧
        ∃ C : Set (OpenPartialHomeomorph P.Sigma Plane),
          (∀ p : P.Sigma, ∃ d ∈ C, p ∈ d.source) ∧
          C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ P.Sigma ∧
          (∀ d1 ∈ C, ∀ d2 ∈ C,
            ∀ y ∈ (d1.symm.trans d2).source,
              0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap) ∧
          ∃ A : ∀ p : P.Sigma, LocalNormalChartData e P.iSigma C p,
            ∀ (p q : P.Sigma) (x : SphereChart.E4),
              x ∈ P.K → x ∈ (A p).E.source → x ∈ (A q).E.source →
              let a := ((A p).E x).1
              let f : Plane → Plane := fun z => ((A q).E ((A p).E.symm (a,z))).2
              0 < LinearMap.det (fderiv ℝ f 0).toLinearMap ∧ f 0 = 0 ∧
                ∃ V : Set Plane, IsOpen V ∧ (0 : Plane) ∈ V ∧
                  (∀ z ∈ V, (a,z) ∈ (A p).E.target ∧
                    (A p).E.symm (a,z) ∈ (A q).E.source) ∧
                  ContDiffOn ℝ ∞ f V := by
  classical
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,hCharts⟩ :=
    ball_safe_packet_actual_positive_normal_charts e m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  have hi : _root_.Topology.IsEmbedding P.iSigma :=
    _root_.Topology.IsEmbedding.subtypeVal.comp
      (Homeomorph.ulift : P.Sigma ≃ₜ ↥P.K).isEmbedding
  have hRange : range P.iSigma = P.K := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact z.down.property
    · intro hy
      exact ⟨ULift.up (⟨y,hy⟩ : ↥P.K),rfl⟩
  have hData : ∀ p : P.Sigma, Nonempty (LocalNormalChartData e P.iSigma C p) := by
    intro p
    obtain ⟨d,hdC,hpd,hDer,hInj,N,hNinj,hNorth,hPhi,hCenterPos,E,hEp,hCenter,
      hFormula,hTarget,hSmooth,hInverseSmooth,hInversePositive,hOpen,hZero⟩ := hCharts p
    refine ⟨{
      d := d
      mem_cover := hdC
      mem_source := hpd
      tangent_derivative := hDer
      tangent_injective := hInj
      N := N
      normal_injective := hNinj
      orthogonal := hNorth
      ambient_derivative := hPhi
      ambient_center_positive := hCenterPos
      E := E
      ambient_source := hEp
      center := hCenter
      inverse_formula := hFormula
      target_parameter := hTarget
      smooth := hSmooth
      inverse_smooth := hInverseSmooth
      inverse_positive := ?_
      inverse_openEmbedding := hOpen
      whole_zero := ?_ }⟩
    · intro z hz
      have hFun : E.symm = (fun w : Plane × Plane =>
          P.iSigma (d.symm (w.1+d p)) + N w.2) := funext hFormula
      rw [hFun]
      exact hInversePositive z hz
    · simpa only [hRange] using hZero
  let A : ∀ p : P.Sigma, LocalNormalChartData e P.iSigma C p :=
    fun p => (hData p).some
  refine ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,?_⟩
  intro p q x hx hxA hxB
  exact actual_overlap_positive e P.iSigma hi.injective C hMax hPositive p q
    (A p) (A q) x (by simpa only [hRange] using hx) hxA hxB

end KnotHolonomy.ProofExecution20261021.Task0304BallSafeNormalTransitions
