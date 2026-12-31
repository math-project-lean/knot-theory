import KnotHolonomy.Dots.Development.FixedConeBridge.SpatialCompactGraphApproximation

/-!
# Real physical compact smooth spatial graph approximants

The real recovery acts on the actual Hilbert-su2 coefficient carrier and
commutes with the literal spatial Clifford matrix.  Projecting the genuine
complex H1 approximants therefore gives compact smooth RealForm functions
with convergence of both their actual values and actual spatial derivatives.
No pointwise reality assumption on the Fourier transform is used.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory
open scoped SchwartzMap LineDeriv InnerProductSpace

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.EuclideanDirac
open SU2OneForm SpatialHessian

theorem realRecovery_complexClifford (xi : Spatial) (a : ComplexForm) :
    realRecovery (complexClifford xi a) = clifford xi (realRecovery a) := by
  have hsm (r : ℝ) (z : SU2ComplexCoefficient.Color) :
      SU2ComplexCoefficient.realRecovery ((r : ℂ) • z) =
        r • SU2ComplexCoefficient.realRecovery z := by
    simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ)] using!
      map_smul SU2ComplexCoefficient.realRecovery r z
  apply PiLp.ext
  intro i
  change SU2ComplexCoefficient.realRecovery
      (∑ j : Fin 4, (principalMatrix xi i j : ℂ) • a j) =
    cliffordVector xi (realRecovery a) i
  rw [← principalMatrix_action, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact hsm (principalMatrix xi i j) (a j)

/-- Actual pointwise real recovery bundled on the genuine L2 classes. -/
def spatialRealRecoveryL2 : SpatialL2 →L[ℝ] Lp RealForm 2 (volume : Measure Spatial) :=
  realRecovery.compLpL 2 volume

theorem spatialRealRecoveryL2_ae (u : SpatialL2) :
    spatialRealRecoveryL2 u =ᵐ[volume] fun x => realRecovery (u x) :=
  realRecovery.coeFn_compLpL u

/-- Real recovery of the actual Cartesian Schwartz field. -/
def spatialRealRecoverySchwartz :
    𝓢(Spatial, ComplexForm) →L[ℝ] 𝓢(Spatial, RealForm) :=
  SchwartzMap.postcompCLM realRecovery

@[simp] theorem spatialRealRecoverySchwartz_apply
    (f : 𝓢(Spatial, ComplexForm)) (x : Spatial) :
    spatialRealRecoverySchwartz f x = realRecovery (f x) := rfl

theorem spatialRealRecoverySchwartz_tsupport (f : 𝓢(Spatial, ComplexForm)) :
    tsupport (spatialRealRecoverySchwartz f) ⊆ tsupport f :=
  tsupport_comp_subset (map_zero realRecovery) f

theorem spatialRealRecoverySchwartz_compact (f : 𝓢(Spatial, ComplexForm))
    (hc : HasCompactSupport (f : Spatial → ComplexForm)) :
    HasCompactSupport (spatialRealRecoverySchwartz f : Spatial → RealForm) :=
  hc.comp_left (map_zero realRecovery)

theorem spatialRealRecoverySchwartz_value (f : 𝓢(Spatial, ComplexForm)) :
    (spatialRealRecoverySchwartz f).toLp 2 volume =
      spatialRealRecoveryL2 (EuclideanDerivatives.value (EuclideanSchwartzCore.lift f)) := by
  rw [EuclideanSchwartzCore.value_lift]
  apply Lp.ext
  filter_upwards [(spatialRealRecoverySchwartz f).coeFn_toLp 2 volume,
    spatialRealRecoveryL2_ae (f.toLp 2 volume), f.coeFn_toLp 2 volume]
    with x hl hr hf
  rw [hl, hr, hf]
  rfl

/-- The literal positive-divergence spatial principal expression on real fields. -/
def spatialRealPrincipal (f : Spatial → RealForm) : Spatial → RealForm :=
  fun x => ∑ j : Fin 3, clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)
    (fderiv ℝ f x (EuclideanSpace.basisFun (Fin 3) ℝ j))

/-- The literal differentiated field remains an actual Schwartz field. -/
def spatialRealSchwartzDifferential (f : 𝓢(Spatial, RealForm)) :
    𝓢(Spatial, RealForm) :=
  ∑ j : Fin 3, SchwartzMap.postcompCLM
    (clifford (EuclideanSpace.basisFun (Fin 3) ℝ j))
    (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} f)

@[simp] theorem spatialRealSchwartzDifferential_apply (f : 𝓢(Spatial, RealForm))
    (x : Spatial) : spatialRealSchwartzDifferential f x = spatialRealPrincipal f x := by
  simp only [spatialRealSchwartzDifferential, SchwartzMap.sum_apply,
    SchwartzMap.postcompCLM_apply, spatialRealPrincipal]
  apply Finset.sum_congr rfl
  intro j _
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]

/-- The actual derivative output of a real Schwartz field in the genuine L2 space. -/
def spatialRealSchwartzOutput (f : 𝓢(Spatial, RealForm)) :
    Lp RealForm 2 (volume : Measure Spatial) :=
  (spatialRealSchwartzDifferential f).toLp 2 volume

theorem spatialRealSchwartzOutput_ae (f : 𝓢(Spatial, RealForm)) :
    spatialRealSchwartzOutput f =ᵐ[volume] spatialRealPrincipal f := by
  filter_upwards [(spatialRealSchwartzDifferential f).coeFn_toLp 2 volume] with x hx
  exact hx.trans (spatialRealSchwartzDifferential_apply f x)

theorem spatialH1Operator_onSchwartz_ae (f : 𝓢(Spatial, ComplexForm)) :
    spatialH1Operator (EuclideanSchwartzCore.lift f) =ᵐ[volume]
      fun x => ∑ j : Fin 3, spatialCoefficient j
        (fderiv ℝ f x (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
  have hj : ∀ j : Fin 3,
      (spatialCoefficient j).compLp
        (EuclideanDerivatives.derivative (EuclideanSpace.basisFun (Fin 3) ℝ j)
          (EuclideanSchwartzCore.lift f)) =ᵐ[volume]
      fun x => spatialCoefficient j
        (fderiv ℝ f x (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
    intro j
    rw [EuclideanSchwartzCore.derivative_lift]
    filter_upwards [(spatialCoefficient j).coeFn_compLp
        ((∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} f).toLp 2 volume),
      (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} f).coeFn_toLp 2 volume]
      with x hc hd
    rw [hc, hd, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [spatialH1Operator_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun j => (spatialCoefficient j).compLp
        (EuclideanDerivatives.derivative (EuclideanSpace.basisFun (Fin 3) ℝ j)
          (EuclideanSchwartzCore.lift f))), ae_all_iff.mpr hj]
    with x hs hjs
  rw [hs]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j _ => hjs j)

/-- Actual coefficient recovery commutes with the genuine differentiated output. -/
theorem spatialRealRecoverySchwartz_output (f : 𝓢(Spatial, ComplexForm)) :
    spatialRealSchwartzOutput (spatialRealRecoverySchwartz f) =
      spatialRealRecoveryL2 (spatialH1Operator (EuclideanSchwartzCore.lift f)) := by
  apply Lp.ext
  filter_upwards [spatialRealSchwartzOutput_ae (spatialRealRecoverySchwartz f),
    spatialRealRecoveryL2_ae (spatialH1Operator (EuclideanSchwartzCore.lift f)),
    spatialH1Operator_onSchwartz_ae f] with x hl hr hf
  rw [hl, hr, hf]
  have hd : fderiv ℝ (spatialRealRecoverySchwartz f) x =
      realRecovery.comp (fderiv ℝ f x) :=
    (realRecovery.hasFDerivAt.comp x (f.hasFDerivAt x)).fderiv
  simp only [spatialRealPrincipal, hd, ContinuousLinearMap.comp_apply, map_sum]
  exact Finset.sum_congr rfl (fun j _ =>
    (realRecovery_complexClifford (EuclideanSpace.basisFun (Fin 3) ℝ j)
      (fderiv ℝ f x (EuclideanSpace.basisFun (Fin 3) ℝ j))).symm)

/-- The approximants now take values in the original real physical coefficient
fiber. Their literal principal derivatives and values converge together. -/
theorem exists_spatial_real_compact_graph_sequence (chi : 𝓢(Spatial, ℂ))
    (hchi : HasCompactSupport (chi : Spatial → ℂ)) (v : SpatialH1) :
    ∃ f : ℕ → 𝓢(Spatial, RealForm),
      (∀ k, HasCompactSupport (f k : Spatial → RealForm)) ∧
      (∀ k, tsupport (f k) ⊆ tsupport chi) ∧
      Tendsto (fun k => ((f k).toLp 2 volume, spatialRealSchwartzOutput (f k))) atTop
        (𝓝 (spatialRealRecoveryL2 (schwartzL2Product chi (EuclideanDerivatives.value v)),
          spatialRealRecoveryL2 (schwartzL2Product chi (spatialH1Operator v) +
            cutoffCommutator chi (EuclideanDerivatives.value v)))) := by
  obtain ⟨f, hfc, hfs, hft⟩ := exists_spatial_compact_graph_sequence chi hchi v
  refine ⟨fun k => spatialRealRecoverySchwartz (f k),
    fun k => spatialRealRecoverySchwartz_compact (f k) (hfc k),
    fun k => (spatialRealRecoverySchwartz_tsupport (f k)).trans (hfs k), ?_⟩
  have hc : Continuous (fun p : SpatialL2 × SpatialL2 =>
      (spatialRealRecoveryL2 p.1, spatialRealRecoveryL2 p.2)) := by fun_prop
  have hh := (hc.tendsto _).comp hft
  simpa only [Function.comp_def, spatialRealRecoverySchwartz_value,
    spatialRealRecoverySchwartz_output] using hh

end KnotHolonomy.Dots.Development.FixedConeBridge
