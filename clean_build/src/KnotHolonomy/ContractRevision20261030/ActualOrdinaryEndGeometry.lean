import KnotHolonomy.ContractRevision20261030.ActualOrdinaryEndGauge
import KnotHolonomy.ContractRevision20261021.ActualEndLocalIsometry

/-!
SOURCE_ONLY. The metric and Levi-Civita part of the actual ordinary end
translation. The baseline chart is the original chart, and the translated
map is literally physical translation composed with its inverse.

The existing product-end metric identity is used only at strict t>1.
It yields the SAME original chart Gram and Christoffel germs for every
outward shift. The physical Levi-Civita formula is transported using the
already proved original metric and inverse differential; no global model
metric or invariant Raw atlas is introduced. These are actual geometric
identifications, not a conditional high-core or local-PDE receiver.

Tensor-slot/reference combination, the actual source rows and the local
restricted norm admission are subsequent edges. In particular no global
finite-jet bound is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryEndGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndParameterGeometry
open NativeEndPhysicalInverse NativeEndParameterMetricTranslation
open NativeRiemannianParameterGram NativeLeviCivitaPullback
open KnotHolonomy.ContractRevision20261021.ActualEndLocalIsometry
open KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalConnectionJets

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- The actual differential of the inverse original chart defines its
original chart metric. This is a literal equality, including totalizations. -/
theorem actualOrdinaryParameterGram_eq (q : ASDGeometry.Complement S.completion) :
    actualParameterGram S.completion S.metricData.metric (extChartAt (𝓡 4) q).symm =
      chartMetric S.metricData.metric q := by
  rfl

def actualTranslatedOrdinaryBase
    (side : Bool) (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q : ASDGeometry.Complement S.completion) : Model 4 → ASDGeometry.Complement S.completion :=
  nativePhysicalEndTranslation S.completion side anchor c hc ∘ (extChartAt (𝓡 4) q).symm

theorem actualTranslatedOrdinaryBase_contMDiffAt
    (side : Bool) (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) q).target)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side) :
    ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞
      (actualTranslatedOrdinaryBase S side anchor c hc q) z := by
  have hf := (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 4) (n := ∞) q hz).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hz)
  exact (nativePhysicalEndTranslation_contMDiffAt S.completion side anchor c hc
    ((extChartAt (𝓡 4) q).symm z) hend).comp z hf

/-- The parameter tangent retains the genuine physical dT_c and the
genuine inverse-chart tangent. It is never identified with an identity map. -/
theorem actualTranslatedOrdinary_parameterTangent
    (side : Bool) (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) q).target)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (v : Model 4) :
    actualParameterTangent S.completion (actualTranslatedOrdinaryBase S side anchor c hc q) z v =
      mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation S.completion side anchor c hc)
        ((extChartAt (𝓡 4) q).symm z)
        (actualParameterTangent S.completion (extChartAt (𝓡 4) q).symm z v) := by
  have hf := (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 4) (n := ∞) q hz).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hz)
  have ht := nativePhysicalEndTranslation_contMDiffAt S.completion side anchor c hc
    ((extChartAt (𝓡 4) q).symm z) hend
  unfold actualParameterTangent actualTranslatedOrdinaryBase
  rw [mfderiv_comp z (ht.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  rfl

/-- The baseline Gram is the SAME original ordinary chart metric. Both
end membership and strict t>1 are retained on a genuine neighborhood. -/
theorem actualTranslatedOrdinaryMetric_germ (hS : S.GeometryConditions)
    (side : Bool) (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) q).target)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d ((extChartAt (𝓡 4) q).symm z).val) :
    actualParameterGram S.completion S.metricData.metric
        (actualTranslatedOrdinaryBase S side anchor c hc q) =ᶠ[𝓝 z]
      chartMetric S.metricData.metric q := by
  have hf := (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 4) (n := ∞) q hz).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hz)
  have htail : (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalEndTail S.completion side :=
    ⟨hend,ht⟩
  filter_upwards [(isOpen_extChartAt_target q).mem_nhds hz,
    hf.continuousAt ((actualPhysicalEndTail_isOpen S.completion side).mem_nhds htail)] with y hy hyt
  have hfy := (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 4) (n := ∞) q hy).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hy)
  exact (nativePhysicalEndTranslation_parameterGram_eq S.completion nu S.metricData hS.metric
    side anchor c hc (extChartAt (𝓡 4) q).symm y (hfy.mdifferentiableAt (by simp))
    hyt.1 hyt.2).trans (congrFun (actualOrdinaryParameterGram_eq S q) y)

private theorem gramChristoffel_germ
    {g h : Model 4 → Matrix (Fin 4) (Fin 4) ℝ} {z : Model 4}
    (heq : g =ᶠ[𝓝 z] h) (out i j : Fin 4) :
    gramChristoffel g out i j =ᶠ[𝓝 z] gramChristoffel h out i j := by
  have hd (a b : Fin 4) :
      fderiv ℝ (fun y => g y a b) =ᶠ[𝓝 z] fderiv ℝ (fun y => h y a b) := by
    have hc : (fun y => g y a b) =ᶠ[𝓝 z] (fun y => h y a b) :=
      heq.mono (fun y hy => congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M a b) hy)
    exact hc.fderiv
  have hall : ∀ᶠ y in 𝓝 z, ∀ a b : Fin 4,
      fderiv ℝ (fun w => g w a b) y = fderiv ℝ (fun w => h w a b) y :=
    eventually_all.mpr (fun a => eventually_all.mpr (fun b => hd a b))
  filter_upwards [heq,hall] with y hy hdy
  simp only [gramChristoffel,hy,hdy]

def actualTranslatedOrdinaryChristoffel
    (side : Bool) (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q : ASDGeometry.Complement S.completion) (out i j : Fin 4) : Model 4 → ℝ :=
  gramChristoffel (actualParameterGram S.completion S.metricData.metric
    (actualTranslatedOrdinaryBase S side anchor c hc q)) out i j

/-- Literal translated Christoffel coefficients have the original fixed
chart germs. No connection correction is dropped in this identification. -/
theorem actualTranslatedOrdinaryChristoffel_germ (hS : S.GeometryConditions)
    (side : Bool) (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) q).target)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d ((extChartAt (𝓡 4) q).symm z).val)
    (out i j : Fin 4) :
    actualTranslatedOrdinaryChristoffel S side anchor c hc q out i j =ᶠ[𝓝 z]
      (fun y => christoffel S.metricData.metric q y out i j) := by
  change gramChristoffel (actualParameterGram S.completion S.metricData.metric
    (actualTranslatedOrdinaryBase S side anchor c hc q)) out i j =ᶠ[𝓝 z]
      gramChristoffel (chartMetric S.metricData.metric q) out i j
  exact gramChristoffel_germ
    (actualTranslatedOrdinaryMetric_germ S hS side anchor c hc q z hz hend ht) out i j

/-- Actual physical Levi-Civita transport on the original strict end.
All geometric premises of the native pullback theorem are supplied by
the original MetricConditions, with no model-metric extension. -/
theorem actualPhysicalEndTranslation_leviCivita_mpullback (hS : S.GeometryConditions)
    (side : Bool) (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q : ASDGeometry.Complement S.completion)
    (hq : q ∈ actualPhysicalEndTail S.completion side)
    (X Y : VectorField (n := 4) (M := ASDGeometry.Complement S.completion))
    (hX : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
      (fun y => (⟨y,X y⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4))))
      (nativePhysicalEndTranslation S.completion side anchor c hc q))
    (hY : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
      (fun y => (⟨y,Y y⟩ : TotalSpace (Model 4) (TangentSpace (𝓡 4))))
      (nativePhysicalEndTranslation S.completion side anchor c hc q)) :
    mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation S.completion side anchor c hc) q
      (leviCivitaFormula S.metricData.metric
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4)
          (nativePhysicalEndTranslation S.completion side anchor c hc) Y)
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4)
          (nativePhysicalEndTranslation S.completion side anchor c hc) X) q) =
      leviCivitaFormula S.metricData.metric Y X
        (nativePhysicalEndTranslation S.completion side anchor c hc q) := by
  have hn : ∀ᶠ y in 𝓝 q, y ∈ actualPhysicalEndTail S.completion side :=
    (actualPhysicalEndTail_isOpen S.completion side).mem_nhds hq
  exact nativeLeviCivita_mpullback S.metricData.metric S.metricData.metric
    (nativePhysicalEndTranslation S.completion side anchor c hc) q
    (nativePhysicalEndTranslation_contMDiffAt S.completion side anchor c hc q hq.1)
    (hn.mono fun y hy => actualPhysicalEndTranslation_isInvertible S.completion nu
      S.metricData hS.metric side anchor c hc y hy)
    (hn.mono fun y hy => actualPhysicalEndTranslation_metric S.completion nu
      S.metricData hS.metric side anchor c hc y hy) X Y hX hY

#print axioms actualOrdinaryParameterGram_eq
#print axioms actualTranslatedOrdinaryBase_contMDiffAt
#print axioms actualTranslatedOrdinary_parameterTangent
#print axioms actualTranslatedOrdinaryMetric_germ
#print axioms actualTranslatedOrdinaryChristoffel_germ
#print axioms actualPhysicalEndTranslation_leviCivita_mpullback
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryEndGeometry
end
