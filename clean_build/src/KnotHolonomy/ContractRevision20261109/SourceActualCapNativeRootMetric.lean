import KnotHolonomy.ContractRevision20261109.SourceActualCapNativeHalfMetric

/-! The actual locally generated unit root transports the full native
half-collar metric. Positivity and smoothness include the branch axis and
time zero. The final existence theorem obtains that root from the original
cap construction, rather than accepting a root or a new metric as input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapNativeRootMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryTube SourceActualCapBoundaryNormal SourceActualCapIntrinsicCollar
open SourceActualCapBoundaryNormalTrivialization SourceActualCapNativeBoundaryGerm
open SourceActualCapNativeBoundaryProjection SourceActualCapNativeHalfMetric

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev NativeCollarRoot := PartialDiffeomorph CollarNormalModel CollarNormalModel
  (CollarNormalSource x d) (CollarNormalSource x d) ∞

def capNativeRootTensor (e : NativeCollarRoot x d) (q : CollarNormalSource x d) :
    TangentSpace CollarNormalModel q →L[ℝ] TangentSpace CollarNormalModel q →L[ℝ] ℝ := by
  let D := mfderiv CollarNormalModel CollarNormalModel e q
  let g := capNativeHalfTensor x d (e q)
  exact (D.precomp ℝ).comp (g.comp D)

theorem capNativeRootTensor_apply (e : NativeCollarRoot x d) (q : CollarNormalSource x d)
    (u v : TangentSpace CollarNormalModel q) :
    capNativeRootTensor x d e q u v = capNativeHalfTensor x d (e q)
      (mfderiv CollarNormalModel CollarNormalModel e q u)
      (mfderiv CollarNormalModel CollarNormalModel e q v) := rfl

theorem capNativeRootTensor_symmetric (e : NativeCollarRoot x d) (q : CollarNormalSource x d)
    (u v : TangentSpace CollarNormalModel q) :
    capNativeRootTensor x d e q u v = capNativeRootTensor x d e q v u := by
  rw [capNativeRootTensor_apply,capNativeRootTensor_apply]
  exact capNativeHalfTensor_symmetric x d (e q)
    (mfderiv CollarNormalModel CollarNormalModel e q u)
    (mfderiv CollarNormalModel CollarNormalModel e q v)

theorem capNativeRootTensor_positive (e : NativeCollarRoot x d) (q : CollarNormalSource x d)
    (hq : q ∈ e.source) (hdepth : (e q).1.2.val < capCollarWidth x d)
    (u : TangentSpace CollarNormalModel q) (hu : u ≠ 0) :
    0 < capNativeRootTensor x d e q u u := by
  have he : e.toOpenPartialHomeomorph.MDifferentiable CollarNormalModel CollarNormalModel :=
    ⟨e.contMDiffOn_toFun.mdifferentiableOn (by simp),
      e.contMDiffOn_invFun.mdifferentiableOn (by simp)⟩
  have hDu : mfderiv CollarNormalModel CollarNormalModel e q u ≠ 0 := by
    intro hz
    exact hu ((he.mfderiv_bijective hq).1 (hz.trans (map_zero _).symm))
  rw [capNativeRootTensor_apply]
  exact capNativeHalfTensor_positive x d (e q) hdepth _ hDu

theorem capNativeRootTensor_quadratic_smooth (e : NativeCollarRoot x d) :
    ContMDiffOn CollarNormalModel.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle CollarNormalModel (CollarNormalSource x d) =>
        capNativeRootTensor x d e z.proj z.2 z.2)
      {z | z.proj ∈ e.source} := by
  have hT := e.contMDiffOn_toFun.contMDiffOn_tangentMapWithin (m := ∞)
    (by simp) e.open_source.uniqueMDiffOn
  have hQ := (capNativeHalfTensor_quadratic_smooth x d).comp_contMDiffOn hT
  apply hQ.congr
  intro z hz
  have he : MDifferentiableAt CollarNormalModel CollarNormalModel e z.proj :=
    (e.contMDiffOn_toFun z.proj hz).mdifferentiableWithinAt (by simp)
      |>.mdifferentiableAt (e.open_source.mem_nhds hz)
  have hD : tangentMapWithin CollarNormalModel CollarNormalModel e e.source z =
      tangentMap CollarNormalModel CollarNormalModel e z :=
    tangentMapWithin_eq_tangentMap (e.open_source.uniqueMDiffOn z.proj hz) he
  change capNativeRootTensor x d e z.proj z.2 z.2 =
    capNativeHalfTensor x d (tangentMapWithin CollarNormalModel CollarNormalModel e e.source z).proj
      (tangentMapWithin CollarNormalModel CollarNormalModel e e.source z).2
      (tangentMapWithin CollarNormalModel CollarNormalModel e e.source z).2
  rw [hD]
  rfl

/-- Every original collar point has an actual full native metric chart;
its projection, normal radius, and half-collar base all remain literal. -/
theorem exists_capNativeRootMetric (n : ℕ) (hn : 0 < n)
    (q0 : CapCollarSource x d) (hq0 : q0.2.val < capNativeCollarWidth x d) :
    ∃ U : Set (CapCollarSource x d), IsOpen U ∧ q0 ∈ U ∧
      U ⊆ {q | q.2.val < capNativeCollarWidth x d} ∧
      ∃ e : NativeCollarRoot x d,
      U ×ˢ univ ⊆ e.source ∧ U ×ˢ univ ⊆ e.target ∧
      (∀ q ∈ U, ∀ v : NormalE2, (e (q,v)).1 = q ∧ ‖(e (q,v)).2‖ = ‖v‖ ∧
        capPositiveNativeProjection x d n q v =
          capBoundaryTube x d ((q.1,coverMap n (e (q,v)).2),q.2.val)) ∧
      (∀ q ∈ U ×ˢ univ, ∀ u : TangentSpace CollarNormalModel q,
        u ≠ 0 → 0 < capNativeRootTensor x d e q u u) ∧
      ContMDiffOn CollarNormalModel.tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle CollarNormalModel (CollarNormalSource x d) =>
          capNativeRootTensor x d e z.proj z.2 z.2) {z | z.proj ∈ U ×ˢ univ} := by
  obtain ⟨U,hU,hqU,hdepth,e,hes,het,hread⟩ :=
    exists_capNativeBoundaryProjection_local x d n hn q0 hq0
  refine ⟨U,hU,hqU,hdepth,e,hes,het,hread,?_,?_⟩
  · intro q hq u hu
    apply capNativeRootTensor_positive x d e q (hes hq) _ u hu
    have hb : (e q).1 = q.1 := (hread q.1 hq.1 q.2).1
    rw [hb]
    exact (hdepth hq.1).trans (capNativeCollarWidth_lt x d)
  · exact (capNativeRootTensor_quadratic_smooth x d e).mono (fun _ hz => hes hz)

#print axioms capNativeRootTensor_quadratic_smooth
#print axioms exists_capNativeRootMetric
end KnotHolonomy.ContractRevision20261109.SourceActualCapNativeRootMetric
