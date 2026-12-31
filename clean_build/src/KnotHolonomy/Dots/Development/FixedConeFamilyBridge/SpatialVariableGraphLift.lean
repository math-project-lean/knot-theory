import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.SpatialSmallPrincipalRegularity
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.SpatialRellich
import KnotHolonomy.Dots.Development.FixedConeBridge.ArclengthScalarLocalization

/-!
# Actual H¹ lift from a dense smooth core and a proved small-principal estimate

Only the literal core value/output equations are required.  Closedness of
the actual variable H¹ graph gives the lift on every graph-domain vector.
Injectivity of the unchanged Bessel value map forces linearity; the already
proved graph estimate supplies its bound.  No all-domain H¹, regularity
estimate, compactness, or approximation certificate is an input.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

open Set Function Filter Topology MeasureTheory

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge

open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.FixedConeBridge
open SU2OneForm SpatialHessian

variable {D C : Type*} [SeminormedAddCommGroup D] [NormedSpace ℝ D]

/-- The actual complexified value/output pair of two bounded physical maps. -/
def spatialRealVariablePair (F G : D →L[ℝ] RealSpatialL2) :
    D →L[ℝ] SpatialL2 × SpatialL2 :=
  (complexifyRealL2.comp F).prod (complexifyRealL2.comp G)

@[simp] theorem spatialRealVariablePair_apply (F G : D →L[ℝ] RealSpatialL2) (u : D) :
    spatialRealVariablePair F G u = (complexifyRealL2 (F u), complexifyRealL2 (G u)) := rfl

variable (a : Fin 3 → MatrixCoefficient) (b : MatrixCoefficient)
  (ha : principalSize a < 1) (F G : D →L[ℝ] RealSpatialL2)
  (d : C → D) (hd : DenseRange d)
  (hcore : ∀ c : C, ∃ w : SpatialH1,
    EuclideanDerivatives.value w = complexifyRealL2 (F (d c)) ∧
    variableH1Operator a b w = complexifyRealL2 (G (d c)))

include ha hd hcore in
/-- Every actual bounded value/output pair lies in the original H¹ graph,
because its dense-core pairs do and that graph has already been proved closed. -/
theorem spatialVariableGraphLift_exists (u : D) :
    ∃ w : SpatialH1, spatialVariableGraph a b w = spatialRealVariablePair F G u := by
  have hc : IsClosed {u : D | spatialRealVariablePair F G u ∈ Set.range (spatialVariableGraph a b)} :=
    (spatialVariableGraph_isClosed_range a b ha).preimage (spatialRealVariablePair F G).continuous
  have hs : Set.range d ⊆ {u : D | spatialRealVariablePair F G u ∈ Set.range (spatialVariableGraph a b)} := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨w, hwv, hwg⟩ := hcore c
    exact ⟨w, Prod.ext hwv hwg⟩
  exact (closure_minimal hs hc) (hd u)

/-- The unique actual H¹ representative forced by the dense core. -/
def spatialVariableGraphLiftValue (u : D) : SpatialH1 :=
  (spatialVariableGraphLift_exists a b ha F G d hd hcore u).choose

theorem spatialVariableGraphLiftValue_graph (u : D) :
    spatialVariableGraph a b (spatialVariableGraphLiftValue a b ha F G d hd hcore u) =
      spatialRealVariablePair F G u :=
  (spatialVariableGraphLift_exists a b ha F G d hd hcore u).choose_spec

theorem spatialVariableGraphLiftValue_value (u : D) :
    EuclideanDerivatives.value (spatialVariableGraphLiftValue a b ha F G d hd hcore u) =
      complexifyRealL2 (F u) :=
  congrArg Prod.fst (spatialVariableGraphLiftValue_graph a b ha F G d hd hcore u)

theorem spatialVariableGraphLiftValue_output (u : D) :
    variableH1Operator a b (spatialVariableGraphLiftValue a b ha F G d hd hcore u) =
      complexifyRealL2 (G u) :=
  congrArg Prod.snd (spatialVariableGraphLiftValue_graph a b ha F G d hd hcore u)

/-- Explicit bound in terms of the actual pair map and the proved variable
graph constant.  The dense-core map contributes no arbitrary estimate. -/
def spatialVariableGraphLiftConstant : ℝ :=
  spatialSmallPrincipalGraphConstant a b * ‖spatialRealVariablePair F G‖

include ha in
theorem spatialVariableGraphLiftConstant_nonneg :
    0 ≤ spatialVariableGraphLiftConstant a b F G :=
  mul_nonneg (spatialSmallPrincipalGraphConstant_pos a b ha).le (norm_nonneg _)

theorem spatialVariableGraphLiftValue_norm_le (u : D) :
    ‖spatialVariableGraphLiftValue a b ha F G d hd hcore u‖ ≤
      spatialVariableGraphLiftConstant a b F G * ‖u‖ := by
  calc
    _ ≤ spatialSmallPrincipalGraphConstant a b *
        ‖spatialVariableGraph a b (spatialVariableGraphLiftValue a b ha F G d hd hcore u)‖ :=
      spatialVariableGraph_bound a b ha _
    _ = spatialSmallPrincipalGraphConstant a b * ‖spatialRealVariablePair F G u‖ := by
      rw [spatialVariableGraphLiftValue_graph]
    _ ≤ spatialSmallPrincipalGraphConstant a b * (‖spatialRealVariablePair F G‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left ((spatialRealVariablePair F G).le_opNorm u)
        (spatialSmallPrincipalGraphConstant_pos a b ha).le
    _ = _ := by rw [spatialVariableGraphLiftConstant, mul_assoc]

/-- Real linearity is a consequence of the actual value identity and the
injective Bessel value operator. -/
def spatialVariableGraphLiftLinear : D →ₗ[ℝ] SpatialH1 where
  toFun := spatialVariableGraphLiftValue a b ha F G d hd hcore
  map_add' u v := by
    apply EuclideanDerivatives.value_injective
    simp only [map_add, spatialVariableGraphLiftValue_value]
  map_smul' t u := by
    apply EuclideanDerivatives.value_injective
    calc
      _ = complexifyRealL2 (F (t • u)) :=
        spatialVariableGraphLiftValue_value a b ha F G d hd hcore (t • u)
      _ = t • complexifyRealL2 (F u) := by rw [map_smul, map_smul]
      _ = (EuclideanDerivatives.value (E := Spatial) (F := ComplexForm)).restrictScalars ℝ
          (t • spatialVariableGraphLiftValue a b ha F G d hd hcore u) := by
        rw [map_smul]
        exact congrArg (fun w : SpatialL2 => t • w)
          (spatialVariableGraphLiftValue_value a b ha F G d hd hcore u).symm

/-- The actual bounded real H¹ lift from the literal dense-core equations. -/
def spatialVariableGraphLift : D →L[ℝ] SpatialH1 :=
  (spatialVariableGraphLiftLinear a b ha F G d hd hcore).mkContinuous
    (spatialVariableGraphLiftConstant a b F G)
    (spatialVariableGraphLiftValue_norm_le a b ha F G d hd hcore)

@[simp] theorem spatialVariableGraphLift_apply (u : D) :
    spatialVariableGraphLift a b ha F G d hd hcore u =
      spatialVariableGraphLiftValue a b ha F G d hd hcore u := rfl

theorem spatialVariableGraphLift_value :
    ((EuclideanDerivatives.value (E := Spatial) (F := ComplexForm)).restrictScalars ℝ).comp
      (spatialVariableGraphLift a b ha F G d hd hcore) = complexifyRealL2.comp F := by
  ext u : 1
  exact spatialVariableGraphLiftValue_value a b ha F G d hd hcore u

theorem spatialVariableGraphLift_output :
    ((variableH1Operator a b).restrictScalars ℝ).comp
      (spatialVariableGraphLift a b ha F G d hd hcore) = complexifyRealL2.comp G := by
  ext u : 1
  exact spatialVariableGraphLiftValue_output a b ha F G d hd hcore u

theorem spatialVariableGraphLift_norm_le :
    ‖spatialVariableGraphLift a b ha F G d hd hcore‖ ≤ spatialVariableGraphLiftConstant a b F G := by
  apply ContinuousLinearMap.opNorm_le_bound _ (spatialVariableGraphLiftConstant_nonneg a b ha F G)
  exact spatialVariableGraphLiftValue_norm_le a b ha F G d hd hcore

include ha hd hcore in
/-- A fixed geometric support and the literal dense-core equations imply
compactness of the unchanged real value map through the proved H¹ lift and
the actual spatial Rellich theorem. -/
theorem spatialRealCompact_of_small_principal_core
    (S : Set Spatial) (hS : IsCompact S)
    (hs : ∀ u : D, ∀ᵐ x : Spatial ∂volume, x ∉ S → F u x = 0) :
    IsCompactOperator F := by
  let L := spatialVariableGraphLift a b ha F G d hd hcore
  have hsupport (u : D) :
      ∀ᵐ x : Spatial ∂volume, x ∉ S → (EuclideanDerivatives.value (L u)) x = 0 := by
    have he : EuclideanDerivatives.value (L u) = complexifyRealL2 (F u) :=
      spatialVariableGraphLiftValue_value a b ha F G d hd hcore u
    rw [he]
    filter_upwards [complexifyRealL2_ae (F u), hs u] with x hx hsu
    intro hxs
    rw [hx, hsu hxs]
    exact map_zero _
  have hc := spatialRellich_of_fixed_support L S hS hsupport
  have hr : IsCompactOperator (spatialRealRecoveryL2.comp
      (((EuclideanDerivatives.value (E := Spatial) (F := ComplexForm)).restrictScalars ℝ).comp L)) :=
    hc.clm_comp spatialRealRecoveryL2
  have heq : spatialRealRecoveryL2.comp
      (((EuclideanDerivatives.value (E := Spatial) (F := ComplexForm)).restrictScalars ℝ).comp L) = F := by
    rw [spatialVariableGraphLift_value]
    ext u : 1
    exact spatialRealRecoveryL2_complexify (F u)
  rwa [heq] at hr

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
