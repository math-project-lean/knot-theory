import KnotHolonomy.Dots.Development.EuclideanDirac.DistributionProductRule
import KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanSchwartzCore
import Mathlib.Topology.Sequences

/-!
# Compact smooth graph approximation of actual localized spatial H1 fields

The approximants are actual Schwartz functions multiplied by the displayed
compact smooth cutoff.  Their values and their existing spatial Dirac outputs
converge in the actual two L2 norms.  Density is obtained from the supplied
Bessel H1 Schwartz core, with no smooth-density assumption in the theorem.
This Cartesian statement supplies no cover descent or native minimal admission.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv InnerProductSpace

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.EuclideanDirac
open SU2OneForm SpatialHessian

/-- The actual smooth cutoff of an actual Schwartz field. -/
def spatialSchwartzCut (chi : 𝓢(Spatial, ℂ)) (f : 𝓢(Spatial, ComplexForm)) :
    𝓢(Spatial, ComplexForm) := SchwartzMap.smulLeftCLM ComplexForm chi f

@[simp] theorem spatialSchwartzCut_apply (chi : 𝓢(Spatial, ℂ))
    (f : 𝓢(Spatial, ComplexForm)) (x : Spatial) :
    spatialSchwartzCut chi f x = chi x • f x :=
  SchwartzMap.smulLeftCLM_apply_apply (by fun_prop) f x

theorem spatialSchwartzCut_tsupport (chi : 𝓢(Spatial, ℂ))
    (f : 𝓢(Spatial, ComplexForm)) :
    tsupport (spatialSchwartzCut chi f) ⊆ tsupport chi := by
  have he : (spatialSchwartzCut chi f : Spatial → ComplexForm) =
      fun x => chi x • f x := funext (spatialSchwartzCut_apply chi f)
  rw [he]
  exact tsupport_smul_subset_left chi f

theorem spatialSchwartzCut_compact (chi : 𝓢(Spatial, ℂ))
    (hchi : HasCompactSupport (chi : Spatial → ℂ)) (f : 𝓢(Spatial, ComplexForm)) :
    HasCompactSupport (spatialSchwartzCut chi f : Spatial → ComplexForm) :=
  hchi.of_isClosed_subset (isClosed_tsupport _) (spatialSchwartzCut_tsupport chi f)

/-- Equality of genuine L2 classes is proved from their actual a.e. representatives. -/
theorem spatialSchwartzCut_value (chi : 𝓢(Spatial, ℂ))
    (f : 𝓢(Spatial, ComplexForm)) :
    EuclideanDerivatives.value (EuclideanSchwartzCore.lift (spatialSchwartzCut chi f)) =
      schwartzL2Product chi (EuclideanDerivatives.value (EuclideanSchwartzCore.lift f)) := by
  rw [EuclideanSchwartzCore.value_lift, EuclideanSchwartzCore.value_lift]
  apply Lp.ext
  filter_upwards [(spatialSchwartzCut chi f).coeFn_toLp 2 volume,
    schwartzL2Product_ae chi (f.toLp 2 volume), f.coeFn_toLp 2 volume]
    with x hc hp hf
  rw [hc, hp, hf, spatialSchwartzCut_apply]

/-- The actual spatial operator obeys the supplied distributional Leibniz rule
on these genuine smooth compact approximants. -/
theorem spatialSchwartzCut_output (chi : 𝓢(Spatial, ℂ))
    (f : 𝓢(Spatial, ComplexForm)) :
    spatialH1Operator (EuclideanSchwartzCore.lift (spatialSchwartzCut chi f)) =
      schwartzL2Product chi (spatialH1Operator (EuclideanSchwartzCore.lift f)) +
        cutoffCommutator chi (EuclideanDerivatives.value (EuclideanSchwartzCore.lift f)) := by
  apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
    (F := ComplexForm) (μ := (volume : Measure Spatial)) (p := 2))
  change (spatialH1Operator (EuclideanSchwartzCore.lift (spatialSchwartzCut chi f)) :
      𝓢'(Spatial, ComplexForm)) =
    ((schwartzL2Product chi (spatialH1Operator (EuclideanSchwartzCore.lift f)) +
      cutoffCommutator chi (EuclideanDerivatives.value (EuclideanSchwartzCore.lift f)) :
        SpatialL2) : 𝓢'(Spatial, ComplexForm))
  rw [spatialH1Operator_distribution, spatialSchwartzCut_value,
    schwartzL2Product_distribution, spatial_distribution_product,
    ← spatialH1Operator_distribution, ← schwartzL2Product_distribution,
    ← cutoffCommutator_distribution]
  exact (map_add (Lp.toTemperedDistributionCLM ComplexForm volume 2) _ _).symm

/-- The displayed commutator is a genuine bounded L2 map for a fixed Schwartz cutoff. -/
def spatialCutoffCommutatorCLM (chi : 𝓢(Spatial, ℂ)) : SpatialL2 →L[ℂ] SpatialL2 :=
  ∑ j : Fin 3, ((spatialCoefficient j).compLpL 2 volume).comp
    (schwartzL2Product (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} chi))

@[simp] theorem spatialCutoffCommutatorCLM_apply (chi : 𝓢(Spatial, ℂ)) (u : SpatialL2) :
    spatialCutoffCommutatorCLM chi u = cutoffCommutator chi u := by
  simp only [spatialCutoffCommutatorCLM, sum_apply, ContinuousLinearMap.comp_apply]
  rfl

/-- The actual localized value/output pair, as a continuous map from the
unchanged Bessel H1 space. -/
def localizedSpatialGraph (chi : 𝓢(Spatial, ℂ)) :
    SpatialH1 →L[ℂ] SpatialL2 × SpatialL2 :=
  ((schwartzL2Product chi).comp EuclideanDerivatives.value).prod
    (((schwartzL2Product chi).comp spatialH1Operator) +
      ((spatialCutoffCommutatorCLM chi).comp EuclideanDerivatives.value))

@[simp] theorem localizedSpatialGraph_apply (chi : 𝓢(Spatial, ℂ)) (v : SpatialH1) :
    localizedSpatialGraph chi v =
      (schwartzL2Product chi (EuclideanDerivatives.value v),
        schwartzL2Product chi (spatialH1Operator v) +
          cutoffCommutator chi (EuclideanDerivatives.value v)) := by
  simp only [localizedSpatialGraph, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, add_apply, spatialCutoffCommutatorCLM_apply]

/-- Actual compact smooth graph approximants, all supported in the fixed cutoff
support, for every actual spatial H1 field. Both graph coordinates converge. -/
theorem exists_spatial_compact_graph_sequence (chi : 𝓢(Spatial, ℂ))
    (hchi : HasCompactSupport (chi : Spatial → ℂ)) (v : SpatialH1) :
    ∃ f : ℕ → 𝓢(Spatial, ComplexForm),
      (∀ k, HasCompactSupport (f k : Spatial → ComplexForm)) ∧
      (∀ k, tsupport (f k) ⊆ tsupport chi) ∧
      Tendsto (fun k =>
        (EuclideanDerivatives.value (EuclideanSchwartzCore.lift (f k)),
          spatialH1Operator (EuclideanSchwartzCore.lift (f k)))) atTop
        (𝓝 (schwartzL2Product chi (EuclideanDerivatives.value v),
          schwartzL2Product chi (spatialH1Operator v) +
            cutoffCommutator chi (EuclideanDerivatives.value v))) := by
  obtain ⟨vseq, hseq, htend⟩ := mem_closure_iff_seq_limit.mp
    (EuclideanSchwartzCore.lift_denseRange (E := Spatial) (F := ComplexForm) v)
  choose f hf using hseq
  have hlift : Tendsto (fun k => EuclideanSchwartzCore.lift (f k)) atTop (𝓝 v) := by
    simpa only [hf] using htend
  refine ⟨fun k => spatialSchwartzCut chi (f k),
    fun k => spatialSchwartzCut_compact chi hchi (f k),
    fun k => spatialSchwartzCut_tsupport chi (f k), ?_⟩
  have hg := ((localizedSpatialGraph chi).continuous.tendsto v).comp hlift
  simpa only [Function.comp_def, localizedSpatialGraph_apply,
    spatialSchwartzCut_value, spatialSchwartzCut_output] using hg

end KnotHolonomy.Dots.Development.FixedConeBridge
