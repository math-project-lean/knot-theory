import KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomSmoothOnUnion
import KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomCartanOnUnion

/-!
Global extension of the SAME literal raw Thom tensor from the actual angular
support. The original reduction neighborhood need not have its closure inside
the normal-chart union. Instead, only the closure of the angular form's actual
nonzero locus is used, together with the original closed surface.

Off that support and the surface, the original coordinate angular covector has
a genuine zero germ. Its Frechet exterior derivative therefore vanishes on
arbitrary coordinate vectors, giving a zero germ of the entire ambient tensor.
The original on-union smoothness and Cartan suppliers are reused unchanged.
The actual constructed Raw discharges the support condition in a separate
receiver; no Euler conclusion or global smoothness is assumed here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeNormalThomLocal
open KnotHolonomy.ContractRevision20261025Resume
open NativeNormalThomOverlap NativeNormalThomGlobalRaw
open NativeNormalThomSmoothOnUnion NativeNormalThomCartanOnUnion

namespace KnotHolonomy.ContractRevision20261029.ActualAngularSupportThomGluing

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- The literal nonzero angular locus, viewed in the actual completed ambient
space. This is computed from S.angularForm and is not a chosen support bound. -/
def angularAmbientSupport (S : ASDSetup.Raw.{u} d nu omega) :
    Set (Completion.Ambient d) :=
  Subtype.val '' {q : ASDGeometry.Complement S.completion | S.angularForm q ≠ 0}

theorem angularForm_zero_germ_off_support
    (S : ASDSetup.Raw.{u} d nu omega) (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∉ closure (angularAmbientSupport S)) :
    ∀ᶠ p in 𝓝 q, S.angularForm p = 0 := by
  have hi : ContinuousAt
      (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) q :=
    continuous_subtype_val.continuousAt
  filter_upwards [hi.eventually (isClosed_closure.isOpen_compl.mem_nhds hq)] with p hp
  by_contra hne
  exact hp (subset_closure ⟨p, hne, rfl⟩)

/-- Both the actual angular support and the actual closed surface are avoided
on a full coordinate neighborhood, so the entire local covector is zero. -/
theorem localAngular_zero_germ_off_support
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (z : Model 4)
    (hz : z ∈ (S.metricData.normalCharts s).chart.source)
    (hzSurface : (S.metricData.normalCharts s).chart z ∉ range (Completion.surfaceMap d))
    (hzSupport : (S.metricData.normalCharts s).chart z ∉ closure (angularAmbientSupport S)) :
    localAngular S s =ᶠ[𝓝 z] (fun _ => 0) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let C := S.metricData.normalCharts s
  have hc : ContinuousAt C.chart z :=
    (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hz)).continuousAt
  filter_upwards [C.chart.open_source.mem_nhds hz,
    hc.eventually (S.completion.surfaceClosed.isOpen_compl.mem_nhds hzSurface),
    hc.eventually (isClosed_closure.isOpen_compl.mem_nhds hzSupport)] with y hy hySurface hySupport
  have hn : ¬ (y 2 = 0 ∧ y 3 = 0) := by
    intro ha
    exact hySurface ((C.surface_iff y hy).mpr ha)
  have hzero : S.angularForm (normalChartPoint S.completion C y hy hn) = 0 := by
    by_contra hne
    exact hySupport (subset_closure ⟨normalChartPoint S.completion C y hy hn, hne, rfl⟩)
  ext v
  calc
    localAngular S s y v =
        S.angularForm (normalChartPoint S.completion C y hy hn)
          (normalChartVector S.completion C y hy hn v) := by
      simpa only [localAngular_apply] using (hS.angular.2.2.2.2.2 s y hy hn v).symm
    _ = 0 := by simp only [hzero, ContinuousLinearMap.zero_apply]

/-- The derivative of that actual zero covector germ vanishes in both arbitrary
coordinate directions. No generation by globally smooth fields is assumed. -/
theorem localThomBilinear_zero_off_support
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (z v w : Model 4)
    (hz : z ∈ (S.metricData.normalCharts s).chart.source)
    (hzSurface : (S.metricData.normalCharts s).chart z ∉ range (Completion.surfaceMap d))
    (hzSupport : (S.metricData.normalCharts s).chart z ∉ closure (angularAmbientSupport S)) :
    localThomBilinear S.cutoff (S.metricData.normalConnections s) z v w = 0 := by
  have hn : ¬ (z 2 = 0 ∧ z 3 = 0) := by
    intro ha
    exact hzSurface (((S.metricData.normalCharts s).surface_iff z hz).mpr ha)
  have he := localAngular_zero_germ_off_support S hS s z hz hzSurface hzSupport
  rw [localThom_eq_cartan4 S hS s z v w hz hn]
  unfold cartan4
  rw [he.fderiv_eq]
  simp

theorem chartThom_zero_off_support
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (q : Completion.Ambient d)
    (hq : q ∈ (S.metricData.normalCharts s).chart.target)
    (hqSurface : q ∉ range (Completion.surfaceMap d))
    (hqSupport : q ∉ closure (angularAmbientSupport S)) :
    chartThom S s q = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let C := S.metricData.normalCharts s
  have hz : C.chart.symm q ∈ C.chart.source := C.chart.map_target hq
  have hzSurface : C.chart (C.chart.symm q) ∉ range (Completion.surfaceMap d) := by
    rw [C.chart.right_inv hq]
    exact hqSurface
  have hzSupport : C.chart (C.chart.symm q) ∉ closure (angularAmbientSupport S) := by
    rw [C.chart.right_inv hq]
    exact hqSupport
  ext v
  rw [chartThom_apply]
  exact localThomBilinear_zero_off_support S hS s (C.chart.symm q)
    (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) C.chart.symm q (v 0))
    (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) C.chart.symm q (v 1)) hz hzSurface hzSupport

theorem rawGlobalThom_zero_off_support
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (q : Completion.Ambient d)
    (hqSurface : q ∉ range (Completion.surfaceMap d))
    (hqSupport : q ∉ closure (angularAmbientSupport S)) :
    rawGlobalThom S q = 0 := by
  by_cases hU : q ∈ normalChartRegion S
  · obtain ⟨s, hs⟩ := mem_iUnion.mp hU
    rw [rawGlobalThom_eq_chart S hS s q hs]
    exact chartThom_zero_off_support S hS s q hs hqSurface hqSupport
  · exact rawGlobalThom_eq_zero S q hU

theorem rawGlobalThom_zero_germ_off_support
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (q : Completion.Ambient d)
    (hqSurface : q ∉ range (Completion.surfaceMap d))
    (hqSupport : q ∉ closure (angularAmbientSupport S)) :
    ∀ᶠ p in 𝓝 q, rawGlobalThom S p = 0 := by
  filter_upwards [S.completion.surfaceClosed.isOpen_compl.mem_nhds hqSurface,
    isClosed_closure.isOpen_compl.mem_nhds hqSupport] with p hpSurface hpSupport
  exact rawGlobalThom_zero_off_support S hS p hpSurface hpSupport

/-- Full original global smoothness of the same tensor, from its actual
angular support closure. This applies to boundary-restricted normal charts. -/
theorem rawGlobalThom_smooth_of_angularSupport_closure
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (hclosure : closure (angularAmbientSupport S) ⊆ normalChartRegion S) :
    SmoothAmbientTwoForm S.completion (rawGlobalThom S) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  refine ⟨rawGlobalThom_alternating S hS, ?_⟩
  intro X Y hX hY q
  by_cases hq : q ∈ normalChartRegion S
  · exact rawGlobalThom_evaluation_contMDiffAt_on_union S hS q hq X Y (hX q) (hY q)
  · have hqSurface : q ∉ range (Completion.surfaceMap d) :=
      fun h => hq (hS.angular.1 (S.normalReduction.contains_surface h))
    have hzero : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞
        (fun _ : Completion.Ambient d => (0 : ℝ)) q := contMDiffAt_const
    apply hzero.congr_of_eventuallyEq
    filter_upwards [rawGlobalThom_zero_germ_off_support S hS q hqSurface
      (fun h => hq (hclosure h))] with p hp
    exact congrArg (fun (T : ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => TangentSpace (𝓡 4) p) ℝ) => T ![X p,Y p]) hp

/-- The literal original Cartan relation at EVERY actual complement point.
Outside the chart union the original angular form has a genuine zero germ. -/
theorem rawGlobalThom_cartan_of_angularSupport_closure
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (hclosure : closure (angularAmbientSupport S) ⊆ normalChartRegion S) :
    CutoffAngularThomRelation S (rawGlobalThom S) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro X Y hX hY q
  by_cases hq : q.val ∈ normalChartRegion S
  · exact rawGlobalThom_original_cartan_on_union S hS X Y hX hY q hq
  · have he := angularForm_zero_germ_off_support S q (fun h => hq (hclosure h))
    have hzero : S.angularForm q = 0 := he.self_of_nhds
    have hder (Z : ASDConfiguration.VectorField (G := S.completion)) :
        mvfderiv (𝓡 4) (fun p => S.angularForm p (Z p)) q = 0 := by
      have hev : (fun p => S.angularForm p (Z p)) =ᶠ[𝓝 q]
          (fun _ => (0 : ℝ)) := by
        filter_upwards [he] with p hp
        exact congrArg (fun (a : TangentSpace (𝓡 4) p →L[ℝ] ℝ) => a (Z p)) hp
      have hd := hev.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ))
      change mvfderiv (𝓡 4) (fun p => S.angularForm p (Z p)) q =
        mvfderiv (𝓡 4) (fun _ : ASDGeometry.Complement S.completion => (0 : ℝ)) q at hd
      rw [hd]
      simp [mvfderiv]
    rw [rawGlobalThom_eq_zero S q.val hq, hder Y, hder X, hzero]
    simp

#print axioms rawGlobalThom_smooth_of_angularSupport_closure
#print axioms rawGlobalThom_cartan_of_angularSupport_closure
end KnotHolonomy.ContractRevision20261029.ActualAngularSupportThomGluing
end
