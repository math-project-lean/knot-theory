import KnotHolonomy.ContractRevision20261114.ActualCapInteriorProductForms075

/-!
SOURCE-FIRST / UNBUILT. Child Lean/import/probe/compiler0.

The original012 raw/coordinate/ChartExterior definitions are unchanged.
This leaf constructs the actual all-slot chart-transition germ and derives
LOCAL exterior naturality from the stock unscaled extDeriv pullback law.
The chart source/target conditions are genuine overlap incidence, not new
SOURCE smoothness/independence premises. Every chart and derivative is on
the literal SAME E4-model cap interior, including its interior axis.

A pointwise globalD is defined by transporting the old ChartExterior back
through the actual chart tangent at the point. Arbitrary-chart readback is
DERIVED from the transition theorem and actual mfderiv chain rule.
C-infinity of globalD and d-squared-zero remain subsequent consumers, not
hidden hypotheses or completed claims here.
No original native higher-D, incoming comparison, Gamma fibre action,
physical measure or flatness of an arbitrary retained connection is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261114.ActualCapProductChartExteriorNaturality075
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114.ActualCapInteriorProductForms075

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

private def pullbackAlong (k : ℕ) (α : CapProductRawForm x d n hn k)
    (f : E4 → ActualCapInterior x d n hn) (z : E4) :
    E4 [⋀^Fin k]→L[ℝ] AdjointModel := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  exact (α (f z)).compContinuousLinearMap
    ((mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) f z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)

/-- The existing manifold germ congruence, with its genuine dependent
tangent cast retained in ALL alternating slots. -/
private theorem pullbackAlong_congr (k : ℕ) (α : CapProductRawForm x d n hn k)
    {f h : E4 → ActualCapInterior x d n hn} {z : E4} (he : f =ᶠ[𝓝 z] h) :
    pullbackAlong x d n hn k α f z = pullbackAlong x d n hn k α h z := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,E4)) (I' := 𝓘(ℝ,E4))
  have hv : f z = h z := he.eq_of_nhds
  have hc (v : Fin k → TangentSpace 𝓘(ℝ,E4) (h z)) :
      α (f z) (fun i => tangentSpaceCast 𝓘(ℝ,E4) (h z) (f z) (v i)) = α (h z) v := by
    rw [hv]
    rfl
  apply ContinuousAlternatingMap.ext
  intro v
  change α (f z) (fun i => mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) f z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (v i))) =
    α (h z) (fun i => mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) h z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (v i)))
  rw [hd]
  exact hc _

private theorem pullbackAlong_comp (k : ℕ) (α : CapProductRawForm x d n hn k)
    (f : E4 → ActualCapInterior x d n hn) (φ : E4 → E4) (z : E4)
    (hf : letI := capInteriorEuclideanChartedSpace x d n hn
      MDifferentiableAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) f (φ z))
    (hφ : DifferentiableAt ℝ φ z) :
    pullbackAlong x d n hn k α (f ∘ φ) z =
      (pullbackAlong x d n hn k α f (φ z)).compContinuousLinearMap (fderiv ℝ φ z) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  have hchain :
      (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) (f ∘ φ) z).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap =
      ((mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) f (φ z)).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ z)).symm.toContinuousLinearMap).comp
          (fderiv ℝ φ z) := by
    rw [mfderiv_comp z hf hφ.mdifferentiableAt,mfderiv_eq_fderiv]
    apply ContinuousLinearMap.ext
    intro w
    change mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) f (φ z)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ z)).symm
          (fderiv ℝ φ z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)))) =
      mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) f (φ z)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ z)).symm (fderiv ℝ φ z w))
    rw [ContinuousLinearEquiv.apply_symm_apply]
  let A : TangentSpace 𝓘(ℝ,E4) (f (φ z)) [⋀^Fin k]→L[ℝ] AdjointModel := α (f (φ z))
  apply ContinuousAlternatingMap.ext
  intro v
  change A (fun i => mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) (f ∘ φ) z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (v i))) =
    A (fun i => mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) f (φ z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ z)).symm (fderiv ℝ φ z (v i))))
  apply congrArg (fun u : Fin k → TangentSpace 𝓘(ℝ,E4) (f (φ z)) => A u)
  funext i
  exact congrArg (fun L : E4 →L[ℝ] TangentSpace 𝓘(ℝ,E4) (f (φ z)) => L (v i)) hchain

/-- The actual original chart coordinate change p -> q, totalized only
as the original partial-chart functions already are. All uses are local. -/
def capProductChartTransition (p q : ActualCapInterior x d n hn) : E4 → E4 := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  exact (chartAt E4 q) ∘ (chartAt E4 p).symm

private theorem transition_contDiffAt (p q : ActualCapInterior x d n hn) (z : E4)
    (hz : letI := capInteriorEuclideanChartedSpace x d n hn
      z ∈ (chartAt E4 p).target)
    (hq : letI := capInteriorEuclideanChartedSpace x d n hn
      (chartAt E4 p).symm z ∈ (chartAt E4 q).source) :
    ContDiffAt ℝ ∞ (capProductChartTransition x d n hn p q) z := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  have hpInv : ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (chartAt E4 p).symm z :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E4)) (x := p)).contMDiffAt
      ((chartAt E4 p).open_target.mem_nhds hz)
  have hqChart : ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (chartAt E4 q)
      ((chartAt E4 p).symm z) :=
    (contMDiffOn_chart (I := 𝓘(ℝ,E4)) (x := q)).contMDiffAt
      ((chartAt E4 q).open_source.mem_nhds hq)
  exact (hqChart.comp z hpInv).contDiffAt

/-- Derived SAME-cap transition germ, with fderiv of the ACTUAL coordinate
change in every slot. No chart-independence or wanted germ is an input. -/
theorem capProductCoordinateForm_transition_germ (k : ℕ)
    (α : CapProductRawForm x d n hn k) (p q : ActualCapInterior x d n hn) (z : E4)
    (hz : letI := capInteriorEuclideanChartedSpace x d n hn
      z ∈ (chartAt E4 p).target)
    (hq : letI := capInteriorEuclideanChartedSpace x d n hn
      (chartAt E4 p).symm z ∈ (chartAt E4 q).source) :
    (capProductCoordinateForm x d n hn k α p) =ᶠ[𝓝 z]
      (fun y => (capProductCoordinateForm x d n hn k α q
        (capProductChartTransition x d n hn p q y)).compContinuousLinearMap
          (fderiv ℝ (capProductChartTransition x d n hn p q) y)) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let c := chartAt E4 p
  let b := chartAt E4 q
  let φ := capProductChartTransition x d n hn p q
  have hnear : ∀ᶠ y in 𝓝 z, y ∈ c.target ∧ c.symm y ∈ b.source := by
    filter_upwards [c.open_target.mem_nhds hz,
      (c.symm.continuousAt hz) (b.open_source.mem_nhds hq)] with y hy hby
    exact ⟨hy,hby⟩
  filter_upwards [hnear] with y hy
  have hφ : ContDiffAt ℝ ∞ φ y := transition_contDiffAt x d n hn p q y hy.1 hy.2
  have hb : φ y ∈ b.target := b.map_source hy.2
  have hback : c.symm =ᶠ[𝓝 y] (b.symm ∘ φ) := by
    filter_upwards [(c.symm.continuousAt hy.1) (b.open_source.mem_nhds hy.2)] with w hw
    exact (b.left_inv hw).symm
  have hbInvSmooth : ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ b.symm (φ y) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E4)) (x := q)).contMDiffAt
      (b.open_target.mem_nhds hb)
  have hbInv : MDifferentiableAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) b.symm (φ y) :=
    hbInvSmooth.mdifferentiableAt (by simp)
  calc
    capProductCoordinateForm x d n hn k α p y = pullbackAlong x d n hn k α c.symm y := rfl
    _ = pullbackAlong x d n hn k α (b.symm ∘ φ) y :=
      pullbackAlong_congr x d n hn k α hback
    _ = (pullbackAlong x d n hn k α b.symm (φ y)).compContinuousLinearMap (fderiv ℝ φ y) :=
      pullbackAlong_comp x d n hn k α b.symm φ y hbInv (hφ.differentiableAt (by simp))
    _ = (capProductCoordinateForm x d n hn k α q (φ y)).compContinuousLinearMap
      (fderiv ℝ φ y) := rfl

private theorem extDerivWithin_open_eq {k : ℕ}
    (β : E4 → E4 [⋀^Fin k]→L[ℝ] AdjointModel) (U : Set E4) (hU : IsOpen U)
    (z : E4) (hz : z ∈ U) : extDerivWithin β U z = extDeriv β z := by
  unfold extDerivWithin extDeriv
  rw [fderivWithin_of_isOpen hU hz]

/-- LOCAL exterior naturality on every actual cap-chart overlap. C∞ of
the actual transition and of the test form coefficient are produced from
the original atlas and the explicit012 test-form criterion. -/
theorem capProductChartExterior_transition (k : ℕ)
    (α : CapProductRawForm x d n hn k) (hα : CapProductFormSmooth x d n hn k α)
    (p q : ActualCapInterior x d n hn) (z : E4)
    (hz : letI := capInteriorEuclideanChartedSpace x d n hn
      z ∈ (chartAt E4 p).target)
    (hq : letI := capInteriorEuclideanChartedSpace x d n hn
      (chartAt E4 p).symm z ∈ (chartAt E4 q).source) :
    capProductChartExterior x d n hn k α p z =
      (capProductChartExterior x d n hn k α q (capProductChartTransition x d n hn p q z)).compContinuousLinearMap (fderiv ℝ (capProductChartTransition x d n hn p q) z) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let b := chartAt E4 q
  let φ := capProductChartTransition x d n hn p q
  have ht : φ z ∈ b.target := b.map_source hq
  have hβ : DifferentiableAt ℝ (capProductCoordinateForm x d n hn k α q) (φ z) :=
    ((hα q (φ z) ht).contDiffAt (b.open_target.mem_nhds ht)).differentiableAt (by simp)
  have hφ : ContDiffAt ℝ ∞ φ z := transition_contDiffAt x d n hn p q z hz hq
  have hg := capProductCoordinateForm_transition_germ x d n hn k α p q z hz hq
  change extDerivWithin (capProductCoordinateForm x d n hn k α p) (chartAt E4 p).target z =
    (extDerivWithin (capProductCoordinateForm x d n hn k α q) b.target (φ z)).compContinuousLinearMap (fderiv ℝ φ z)
  rw [extDerivWithin_open_eq _ _ (chartAt E4 p).open_target z hz,
    extDerivWithin_open_eq _ _ b.open_target (φ z) ht]
  exact hg.extDeriv_eq.trans (extDeriv_pullback hβ hφ (by simp))

/-- Pointwise global operator on the OLD raw carrier: transport the OLD
local ChartExterior through the actual chart tangent at its own point.
Arbitrary-chart readback/smoothness/d²0 are not assumed in this definition. -/
def capProductGlobalD (k : ℕ) (α : CapProductRawForm x d n hn k) :
    CapProductRawForm x d n hn (k + 1) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  exact fun y =>
    (capProductChartExterior x d n hn k α y ((chartAt E4 y) y)).compContinuousLinearMap
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) ((chartAt E4 y) y)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) (chartAt E4 y) y))

/-- Actual GLOBAL assembly readback in EVERY original cap chart. The
point-dependent chart choice in globalD need not vary smoothly: naturality
removes that choice pointwise. Smoothness/d²0 are separate next proofs. -/
theorem capProductGlobalD_coordinateForm (k : ℕ)
    (α : CapProductRawForm x d n hn k) (hα : CapProductFormSmooth x d n hn k α)
    (p : ActualCapInterior x d n hn) (z : E4)
    (hz : letI := capInteriorEuclideanChartedSpace x d n hn
      z ∈ (chartAt E4 p).target) :
    capProductCoordinateForm x d n hn (k + 1) (capProductGlobalD x d n hn k α) p z =
      capProductChartExterior x d n hn k α p z := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let c := chartAt E4 p
  let q := c.symm z
  let b := chartAt E4 q
  let φ := capProductChartTransition x d n hn p q
  have hq : q ∈ b.source := mem_chart_source E4 q
  have hcInvSmooth : ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ c.symm z :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E4)) (x := p)).contMDiffAt
      (c.open_target.mem_nhds hz)
  have hcInv : MDifferentiableAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) c.symm z :=
    hcInvSmooth.mdifferentiableAt (by simp)
  have hbSmooth : ContMDiffAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ b q :=
    (contMDiffOn_chart (I := 𝓘(ℝ,E4)) (x := q)).contMDiffAt
      (b.open_source.mem_nhds hq)
  have hb : MDifferentiableAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) b q :=
    hbSmooth.mdifferentiableAt (by simp)
  have hmf : mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) φ z =
      (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) b q).comp (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c.symm z) :=
    mfderiv_comp z hb hcInv
  have hder (v : E4) : fderiv ℝ φ z v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ z))
        (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) b q
          (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c.symm z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))) := by
    have he := congrArg (fun L : TangentSpace 𝓘(ℝ,E4) z →L[ℝ]
        TangentSpace 𝓘(ℝ,E4) (φ z) =>
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ z))
        (L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))) hmf
    rw [mfderiv_eq_fderiv] at he
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ z))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ z)).symm
          (fderiv ℝ φ z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)))) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ z))
        (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) b q
          (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c.symm z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))) at he
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using he
  have hnat := capProductChartExterior_transition x d n hn k α hα p q z hz hq
  apply ContinuousAlternatingMap.ext
  intro v
  change capProductChartExterior x d n hn k α q (φ z)
      (fun i => (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ z))
        (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) b q
          (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c.symm z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (v i))))) =
    capProductChartExterior x d n hn k α p z v
  calc
    _ = capProductChartExterior x d n hn k α q (φ z)
        (fun i => fderiv ℝ φ z (v i)) := by
      congr 1
      funext i
      exact (hder (v i)).symm
    _ = capProductChartExterior x d n hn k α p z v :=
      congrArg (fun A : E4 [⋀^Fin (k + 1)]→L[ℝ] AdjointModel => A v) hnat.symm

end KnotHolonomy.ContractRevision20261114.ActualCapProductChartExteriorNaturality075
