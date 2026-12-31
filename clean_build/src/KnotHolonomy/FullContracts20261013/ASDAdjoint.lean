import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverDeckGauge
import KnotHolonomy.FullContracts20261013.ASDSectors
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Star.Module
noncomputable section
open scoped ComplexConjugate BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.FullContracts20261013.ASDAdjoint
universe u
variable (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]
/-- A norm synonym of the actual continuous endomorphisms, not a matrix carrier. -/
def FrobeniusEnd := V →L[ℂ] V
namespace FrobeniusEnd
instance : AddCommGroup (FrobeniusEnd V) := inferInstanceAs (AddCommGroup (V →L[ℂ] V))
instance : Module ℂ (FrobeniusEnd V) := inferInstanceAs (Module ℂ (V →L[ℂ] V))
instance : Module ℝ (FrobeniusEnd V) := inferInstanceAs (Module ℝ (V →L[ℂ] V))
instance : IsScalarTower ℝ ℂ (FrobeniusEnd V) := inferInstanceAs (IsScalarTower ℝ ℂ (V →L[ℂ] V))
abbrev toEnd (A : FrobeniusEnd V) : V →L[ℂ] V := A
/-- Linear evaluation on a fixed orthonormal basis. Its induced metric is basis independent. -/
def unscaledEvaluation : FrobeniusEnd V →ₗ[ℂ]
    WithLp 2 (Fin (Module.finrank ℂ V) → V) where
  toFun A := WithLp.toLp 2 (fun i => toEnd V A ((stdOrthonormalBasis ℂ V) i))
  map_add' A B := by ext i; rfl
  map_smul' r A := by ext i; rfl
lemma unscaledEvaluation_injective : Function.Injective (unscaledEvaluation V) := by
  intro A B h
  apply ContinuousLinearMap.coe_injective
  apply (stdOrthonormalBasis ℂ V).toBasis.ext
  intro i
  exact congrArg (fun f : WithLp 2 (Fin (Module.finrank ℂ V) → V) => f i) h
/-- The original su(2) convention is negative one-half of the trace. -/
def evaluation : FrobeniusEnd V →ₗ[ℂ]
    WithLp 2 (Fin (Module.finrank ℂ V) → V) :=
  (Real.sqrt (1 / 2) : ℂ) • unscaledEvaluation V
lemma evaluation_injective : Function.Injective (evaluation V) := by
  intro A B h
  apply unscaledEvaluation_injective V
  have hn : (Real.sqrt (1 / 2) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 1 / 2)))
  exact (smul_right_injective _ hn) h
instance : NormedAddCommGroup (FrobeniusEnd V) :=
  NormedAddCommGroup.induced _ _ (evaluation V) (evaluation_injective V)
instance : InnerProductSpace ℂ (FrobeniusEnd V) := InnerProductSpace.induced (evaluation V)
instance : InnerProductSpace ℝ (FrobeniusEnd V) := InnerProductSpace.rclikeToReal ℂ _
instance : FiniteDimensional ℂ (FrobeniusEnd V) :=
  inferInstanceAs (FiniteDimensional ℂ (V →L[ℂ] V))
instance : FiniteDimensional ℝ (FrobeniusEnd V) :=
  inferInstanceAs (FiniteDimensional ℝ (V →L[ℂ] V))
/-- The identity is a homeomorphic linear equivalence to the original operator topology. -/
def operatorLinearEquiv : FrobeniusEnd V ≃ₗ[ℂ] (V →L[ℂ] V) := LinearEquiv.refl ℂ _
def operatorEquiv : FrobeniusEnd V ≃L[ℂ] (V →L[ℂ] V) :=
  (operatorLinearEquiv V).toContinuousLinearEquiv
/-- The defining Hilbert--Schmidt pairing equals the intrinsic adjoint trace. -/
lemma inner_eq_trace (A B : FrobeniusEnd V) :
    inner ℂ A B = (1 / 2 : ℂ) *
      LinearMap.trace ℂ V (((toEnd V A).adjoint.comp (toEnd V B)).toLinearMap) := by
  change inner ℂ ((evaluation V) A) ((evaluation V) B) = _
  simp only [evaluation, LinearMap.smul_apply, inner_smul_left, inner_smul_right]
  have hs : (Real.sqrt (1 / 2) : ℂ) * starRingEnd ℂ (Real.sqrt (1 / 2) : ℂ) =
      (1 / 2 : ℂ) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [← mul_assoc, hs]
  congr 1
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ V)]
  change (∑ i, inner ℂ (toEnd V A ((stdOrthonormalBasis ℂ V) i))
    (toEnd V B ((stdOrthonormalBasis ℂ V) i))) = _
  apply Finset.sum_congr rfl
  intro i hi
  exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
instance : Star (FrobeniusEnd V) := inferInstanceAs (Star (V →L[ℂ] V))
instance : StarAddMonoid (FrobeniusEnd V) := inferInstanceAs (StarAddMonoid (V →L[ℂ] V))
instance : StarModule ℝ (FrobeniusEnd V) := inferInstanceAs (StarModule ℝ (V →L[ℂ] V))
def trace : FrobeniusEnd V →ₗ[ℝ] ℂ :=
  ((LinearMap.trace ℂ V).comp (ContinuousLinearMap.coeLM ℂ)).restrictScalars ℝ
end FrobeniusEnd
/-- Exactly the traceless skew-Hermitian actual endomorphisms as a REAL submodule. -/
def adjointSubmodule : Submodule ℝ (FrobeniusEnd V) :=
  skewAdjoint.submodule ℝ (FrobeniusEnd V) ⊓ LinearMap.ker (FrobeniusEnd.trace V)
abbrev AdjointFiber := adjointSubmodule V
instance : InnerProductSpace ℝ (AdjointFiber V) := inferInstance
instance : FiniteDimensional ℝ (AdjointFiber V) := inferInstance
instance : CompleteSpace (AdjointFiber V) := FiniteDimensional.complete ℝ _
/-- Literal projection back to the continuous endomorphism on the same fiber. -/
def AdjointFiber.toEnd (A : AdjointFiber V) : V →L[ℂ] V := A.val

/-- Continuous inclusion into the original endomorphism space, with its original norm. -/
def AdjointFiber.endInclusion : AdjointFiber V →L[ℝ] (V →L[ℂ] V) :=
  ((FrobeniusEnd.operatorEquiv V).toContinuousLinearMap.restrictScalars ℝ).comp
    (adjointSubmodule V).subtypeL

/-- The same actual endomorphism, restricted to the underlying real vector space. -/
def AdjointFiber.realEndInclusion [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] :
    AdjointFiber V →L[ℝ] (V →L[ℝ] V) :=
  LinearMap.toContinuousLinearMap {
    toFun A := (AdjointFiber.toEnd V A).restrictScalars ℝ
    map_add' A B := by ext x; rfl
    map_smul' r A := by
      ext x
      change (r : ℂ) • (AdjointFiber.toEnd V A x) = r • (AdjointFiber.toEnd V A x)
      exact IsScalarTower.algebraMap_smul ℂ r _ }

/-- The true point norm is the normalized Frobenius norm; this is not an operator-norm formula. -/
theorem AdjointFiber.norm_sq_trace (A : AdjointFiber V) :
    ‖A‖ ^ 2 = (1 / 2 : ℝ) * (LinearMap.trace ℂ V
      (((AdjointFiber.toEnd V A).adjoint.comp (AdjointFiber.toEnd V A)).toLinearMap)).re := by
  change ‖A.val‖ ^ 2 = _
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), FrobeniusEnd.inner_eq_trace]
  simp [AdjointFiber.toEnd, FrobeniusEnd.toEnd]

open Set Function Bundle Manifold
open scoped _root_.Topology ContDiff Manifold Bundle
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G)

instance fiberFiniteDimensional (q : ASDGeometry.Complement G) :
    FiniteDimensional ℂ (E.Fiber q) :=
  FiniteDimensional.of_injective
    (VectorBundle.continuousLinearEquivAt ℂ SU2Model E.Fiber q).toLinearMap
    (VectorBundle.continuousLinearEquivAt ℂ SU2Model E.Fiber q).injective
instance fiberRealFiniteDimensional (q : ASDGeometry.Complement G) :
    FiniteDimensional ℝ (E.Fiber q) :=
  FiniteDimensional.of_injective
    (VectorBundle.continuousLinearEquivAt ℝ SU2Model E.Fiber q).toLinearMap
    (VectorBundle.continuousLinearEquivAt ℝ SU2Model E.Fiber q).injective
instance fiberCompleteSpace (q : ASDGeometry.Complement G) : CompleteSpace (E.Fiber q) :=
  VectorBundle.completeSpace ℂ SU2Model E.Fiber q

/-- Fibers are precisely the endomorphisms of the original rank-two bundle. -/
abbrev Fiber (q : ASDGeometry.Complement G) : Type u := AdjointFiber (E.Fiber q)
abbrev AdjointModel : Type := AdjointFiber SU2Model
/-- Pin the canonical operator norm so nested coefficient operators use the
same inherited trace-Hilbert topology at every elaboration level. -/
instance modelEndNormedAddGroup : NormedAddCommGroup (AdjointModel →L[ℝ] AdjointModel) :=
  inferInstance
instance modelEndNormedSpace : NormedSpace ℝ (AdjointModel →L[ℝ] AdjointModel) :=
  inferInstance
abbrev EndModel := SU2Model →L[ℂ] SU2Model

/-- Literal matrix entries in the fixed standard rank-two orthonormal basis. -/
def modelMatrix (T : AdjointModel) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 :=
  fun i j => AdjointFiber.toEnd SU2Model T (EuclideanSpace.basisFun (Fin 2) ℂ j) i

/-- Exact geometric adapter to the already proved original Hilbert su(2) model.
The equality fixes every matrix entry; an arbitrary real-space isometry cannot
serve as the identification. Its construction remains an explicit output. -/
def ModelIdentification :=
  { e : AdjointModel ≃ₗᵢ[ℝ]
      KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2 //
    ∀ T : AdjointModel,
      KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toMatrix (e T) =
        modelMatrix T }

def ModelIdentificationGoal : Prop := Nonempty ModelIdentification

abbrev EndFiber (q : ASDGeometry.Complement G) := E.Fiber q →L[ℂ] E.Fiber q

/-- The total topology is the literal induced subspace topology in the canonical
Hom bundle. It is fixed before the vector-bundle construction goal is stated. -/
instance adjointTotalTopology : TopologicalSpace (TotalSpace AdjointModel (Fiber E)) :=
  TopologicalSpace.induced
    (fun p : TotalSpace AdjointModel (Fiber E) =>
      (⟨p.proj, AdjointFiber.toEnd _ p.snd⟩ : TotalSpace EndModel (EndFiber E)))
    inferInstance

/-- Pointwise unitary-frame conjugation of the actual continuous endomorphism. -/
def conjugateInFrame (q : ASDGeometry.Complement G)
    (U : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (T : Fiber E q) : EndModel :=
  U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((AdjointFiber.toEnd _ T).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Geometric OUTPUT data on the predetermined actual fiber and total topology.
Every local adjoint trivialization must be induced by a local unitary frame.
There are no elliptic estimates, Fredholm statements or ASD assumptions here. -/
structure Geometry where
  [fiberBundle : FiberBundle AdjointModel (Fiber E)]
  [vectorBundle : VectorBundle ℝ AdjointModel (Fiber E)]
  [smoothBundle : letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffVectorBundle ∞ AdjointModel (Fiber E) (𝓡 4)]
  inclusion_smooth : letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff ((𝓡 4).prod 𝓘(ℝ,AdjointModel))
    ((𝓡 4).prod 𝓘(ℝ,SU2Model →L[ℝ] SU2Model)) ∞
    (fun p : TotalSpace AdjointModel (Fiber E) =>
      (⟨p.proj,(AdjointFiber.toEnd _ p.snd).restrictScalars ℝ⟩ :
        TotalSpace (SU2Model →L[ℝ] SU2Model) (fun q => E.Fiber q →L[ℝ] E.Fiber q)))
  unitaryFrame : ∀ (a q : ASDGeometry.Complement G),
    q ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet →
      E.Fiber q ≃ₗᵢ[ℂ] SU2Model
  frame_conjugation : ∀ (a q : ASDGeometry.Complement G)
      (hq : q ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet) (T : Fiber E q),
    AdjointFiber.toEnd _
      ((trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt ℝ q hq T) =
        conjugateInFrame E q (unitaryFrame a q hq) T


def GeometryGoal : Prop := Nonempty (Geometry E)

abbrev Section := ∀ q : ASDGeometry.Complement G, Fiber E q
abbrev OriginalSection := ∀ q : ASDGeometry.Complement G, E.Fiber q

/-- The actual induced derivative, evaluated on the original bundle section.
Tensoriality in the test section is a theorem to prove, not a supplied field. -/
def derivativeAction (A : E.NativeConnection) (T : Section E) (s : OriginalSection E)
    (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) : E.Fiber q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    A (fun p => AdjointFiber.toEnd _ (T p) (s p)) q v -
      AdjointFiber.toEnd _ (T q) (A s q v)

def SmoothOriginalSection (s : OriginalSection E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun q => (⟨q,s q⟩ : TotalSpace SU2Model E.Fiber))

def SmoothSection (J : Geometry E) (T : Section E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
    (fun q => (⟨q,T q⟩ : TotalSpace AdjointModel (Fiber E)))

/-- A native covariant derivative on the actual adjoint bundle is accepted only
when it equals the commutator action of the originally given bundle connection.
The subtype is an OUTPUT carrier, not an assertion that it is inhabited. -/
def NativeAdjointConnection (J : Geometry E) (A : E.NativeConnection) : Type _ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact { D : CovariantDerivative (𝓡 4) AdjointModel (Fiber E) //
    CovariantDerivative.ContMDiffCovariantDerivative D ∞ ∧
    ∀ (T : Section E) (s : OriginalSection E),
      SmoothSection E J T → SmoothOriginalSection E s →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        AdjointFiber.toEnd _ (D T q v) (s q) = derivativeAction E A T s q v }

/-- Existence is intentionally not asserted for arbitrary nonunitary connections. -/
def InducedConnectionGoal (J : Geometry E) (A : E.NativeConnection) : Prop :=
  Nonempty (NativeAdjointConnection E J A)



/-! ## Literal orbifold uniformizing core

The following are geometric construction OUTPUTS for the original radius-preserving
normal cover. No arbitrary smoothness predicate is accepted as the core, and no
maximal weak Sobolev domain is identified with its closure by definition.
-/

/-- Actual inverse image of the surface complement in the original cover source. -/
def OffAxisSource (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) : Set (Model 4) :=
  { z | z ∈ ASDGeometry.uniformizingSource G ν C ∧
    ASDGeometry.uniformizingMap G ν C z ∉ range (Completion.surfaceMap d) }

def coverPoint (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (z : OffAxisSource (G := G) ν C) : ASDGeometry.Complement G :=
  ⟨ASDGeometry.uniformizingMap G ν C z.val,z.property.2⟩

/-- Actual differential of the radius-preserving base cover, restricted to the complement. -/
def coverTangent (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (z : OffAxisSource (G := G) ν C) : Model 4 →L[ℝ]
      TangentSpace (𝓡 4) (coverPoint ν C z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    (ASDGeometry.inclusionDerivativeInverse G (coverPoint ν C z)).comp
      ((ASDGeometry.uniformizingDerivative G ν C z.val).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm.toContinuousLinearMap)

/-- The fixed generator, in the original Circle convention. -/
def deckCircle (ν : ℕ) (k : ℤ) : Circle := Circle.exp (2 * Real.pi * (k : ℝ) / (ν : ℝ))

/-- Literal original normalRotation, not a separately chosen sign convention. -/
def deckCoordinates (ν : ℕ) (k : ℤ) (z : Model 4) : Model 4 :=
  ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion
    (KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.normalRotation
      (deckCircle ν k) (ASDGeometry.normalProjection z))

/-- The original inverse-gauge deck character, acting on the genuine rank-two model.
Its sign is inherited literally from CompatibleCover.deckGauge, not guessed from
an exponential expression for an independently chosen meridional holonomy. -/
def deckUnitaryAction (ν ell : ℕ) (k : ℤ) (v : SU2Model) : SU2Model :=
  WithLp.toLp 2 (fun i => ∑ j : Fin 2,
    ((KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.deckGauge
      ell (deckCircle ν k) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) i j) * v j)

/-- Local geometric orbifold lift, including its actual adjoint holonomy.
The original denominator-multiple condition νomega = ell is explicit. The
full SU(2) deck character is the already constructed inverse killing-gauge character. -/
structure OrbifoldChart (ν : ℕ) (omega : ℝ) where
  chart : ASDGeometry.AdaptedNormalChart G
  positive_order : 0 < ν
  uniformizing_open : IsOpen (ASDGeometry.uniformizingSource G ν chart)
  ell : ℕ
  original_cover_integrality : (ν : ℝ) * omega = ell
  offAxis_open : IsOpen (OffAxisSource (G := G) ν chart)
  fiberIsometry : ∀ z : OffAxisSource (G := G) ν chart,
    Fiber E (coverPoint ν chart z) ≃ₗᵢ[ℝ] AdjointModel
  unitaryFrame : ∀ z : OffAxisSource (G := G) ν chart,
    E.Fiber (coverPoint ν chart z) ≃ₗᵢ[ℂ] SU2Model
  frame_inverse_smooth :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let U : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := G) ν chart,offAxis_open⟩
    ContMDiff ((𝓘(ℝ,Model 4)).prod 𝓘(ℝ,SU2Model))
      ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun p : U × SU2Model =>
        (⟨coverPoint ν chart p.1,(unitaryFrame p.1).symm p.2⟩ : TotalSpace SU2Model E.Fiber))
  frame_evaluation_smooth : ∀ (s : OriginalSection E), SmoothOriginalSection E s →
    letI := G.ambientCharts
    letI := G.ambientManifold
    let U : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := G) ν chart,offAxis_open⟩
    ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,SU2Model) ∞
      (fun z : U => unitaryFrame z (s (coverPoint ν chart z)))
  frame_conjugation : ∀ (z : OffAxisSource (G := G) ν chart)
      (T : Fiber E (coverPoint ν chart z)),
    AdjointFiber.toEnd _ (fiberIsometry z T) =
      conjugateInFrame E _ (unitaryFrame z) T
  isotropy : ℤ → AdjointModel ≃ₗᵢ[ℝ] AdjointModel
  isotropy_actual : ∀ (k : ℤ) (T : AdjointModel) (v : SU2Model),
    AdjointFiber.toEnd _ (isotropy k T) v =
      deckUnitaryAction ν ell k
        (AdjointFiber.toEnd _ T (deckUnitaryAction ν ell (-k) v))
  isotropy_zero : isotropy 0 = LinearIsometryEquiv.refl ℝ AdjointModel
  isotropy_add : ∀ (k l : ℤ) (T : AdjointModel),
    isotropy (k+l) T = isotropy k (isotropy l T)
  isotropy_order : ∀ T : AdjointModel, isotropy (ν : ℤ) T = T
  deck_source : ∀ (k : ℤ) (z : Model 4),
    z ∈ ASDGeometry.uniformizingSource G ν chart →
      deckCoordinates ν k z ∈ ASDGeometry.uniformizingSource G ν chart
  deck_base : ∀ (k : ℤ) (z : Model 4),
    z ∈ ASDGeometry.uniformizingSource G ν chart →
      ASDGeometry.uniformizingMap G ν chart (deckCoordinates ν k z) =
        ASDGeometry.uniformizingMap G ν chart z
  deck_fibers : ∀ (k : ℤ) (z w : OffAxisSource (G := G) ν chart)
      (hw : w.val = deckCoordinates ν k z.val)
      (hbase : coverPoint ν chart w = coverPoint ν chart z)
      (T : Fiber E (coverPoint ν chart z)),
    fiberIsometry w (hbase.symm ▸ T) = isotropy k (fiberIsometry z T)

/-- This extension is a local evaluation device; smoothness across the axis is
required by the subsequent smooth-extension predicate, never asserted here. -/
def localLift {ν : ℕ} {omega : ℝ} (C : OrbifoldChart E ν omega)
    (T : Section E) (z : Model 4) : AdjointModel := by
  classical
  exact if hz : z ∈ OffAxisSource (G := G) ν C.chart then
    C.fiberIsometry ⟨z,hz⟩ (T (coverPoint ν C.chart ⟨z,hz⟩)) else 0

/-- Smooth equivariant extension of the literal pulled-back section to the axis. -/
def OrbifoldSmoothInChart {ν : ℕ} {omega : ℝ} (C : OrbifoldChart E ν omega)
    (T : Section E) : Prop :=
  ∃ f : Model 4 → AdjointModel,
    ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν C.chart) ∧
    (∀ z : OffAxisSource (G := G) ν C.chart,
      f z.val = C.fiberIsometry z (T (coverPoint ν C.chart z))) ∧
    (∀ (k : ℤ) (z : Model 4), z ∈ ASDGeometry.uniformizingSource G ν C.chart →
      f (deckCoordinates ν k z) = C.isotropy k (f z))

/-- A genuine smooth local change between two uniformizing charts, with
smooth isometric fiber transition agreeing with the same physical adjoint fiber. -/
structure OrbifoldTransition {ν : ℕ} {omega : ℝ}
    (C C' : OrbifoldChart E ν omega) where
  change : OpenPartialHomeomorph (Model 4) (Model 4)
  source_subset : change.source ⊆ ASDGeometry.uniformizingSource G ν C.chart
  target_subset : change.target ⊆ ASDGeometry.uniformizingSource G ν C'.chart
  smooth : ContDiffOn ℝ ∞ change change.source
  smooth_inverse : ContDiffOn ℝ ∞ change.symm change.target
  base_agreement : ∀ z ∈ change.source,
    ASDGeometry.uniformizingMap G ν C'.chart (change z) =
      ASDGeometry.uniformizingMap G ν C.chart z
  linear : Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel
  linear_smooth : ContDiffOn ℝ ∞
    (fun z => (linear z).toContinuousLinearEquiv.toContinuousLinearMap) change.source
  linear_inverse_smooth : ContDiffOn ℝ ∞
    (fun z => (linear z).symm.toContinuousLinearEquiv.toContinuousLinearMap) change.source
  actual_transition : ∀ (z : OffAxisSource (G := G) ν C.chart)
      (w : OffAxisSource (G := G) ν C'.chart)
      (hz : z.val ∈ change.source) (hw : w.val = change z.val)
      (hbase : coverPoint ν C'.chart w = coverPoint ν C.chart z)
      (T : Fiber E (coverPoint ν C.chart z)),
    linear z.val (C.fiberIsometry z T) = C'.fiberIsometry w (hbase.symm ▸ T)

/-- A geometric chart family covering every point of the actual singular surface.
Compatibility is specified below by local lifts of the actual bundle transition.
No Sobolev or Fredholm assertion occurs in this data. -/
structure OrbifoldAtlas (ν : ℕ) (omega : ℝ) where
  charts : Completion.Surface d → OrbifoldChart E ν omega
  covers_surface : ∀ s : Completion.Surface d,
    Completion.surfaceMap d s ∈ (charts s).chart.chart.target
  overlap : ∀ (s t : Completion.Surface d) (z w : Model 4),
    z ∈ ASDGeometry.uniformizingSource G ν (charts s).chart →
    w ∈ ASDGeometry.uniformizingSource G ν (charts t).chart →
    ASDGeometry.uniformizingMap G ν (charts s).chart z =
      ASDGeometry.uniformizingMap G ν (charts t).chart w →
    ∃ F : OrbifoldTransition E (charts s) (charts t),
      z ∈ F.change.source ∧ F.change z = w

def OrbifoldSmoothSection {ν : ℕ} {omega : ℝ} (L : OrbifoldAtlas E ν omega)
    (J : Geometry E) (T : Section E) : Prop :=
  SmoothSection E J T ∧ ∀ s, OrbifoldSmoothInChart E (L.charts s) T

/-- Actual pulled-back connection coefficients must extend smoothly to the cover.
The equality with the native derivative is evaluated on every smooth actual
section; it is not an unrelated comparison operator. -/
def CoverConnectionCondition {ν : ℕ} {omega : ℝ} (C : OrbifoldChart E ν omega)
    (J : Geometry E) (A : E.NativeConnection) (D : NativeAdjointConnection E J A)
    (B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact
    ContDiffOn ℝ ∞ B (ASDGeometry.uniformizingSource G ν C.chart) ∧
    (∀ (z : Model 4), z ∈ ASDGeometry.uniformizingSource G ν C.chart →
      ∀ (v : Model 4) (a b : AdjointModel),
        inner ℝ (B z v a) b + inner ℝ a (B z v b) = 0) ∧
    ∀ (T : Section E), SmoothSection E J T →
      ∀ (z : OffAxisSource (G := G) ν C.chart) (v : Model 4),
        fderivWithin ℝ (localLift E C T) (OffAxisSource (G := G) ν C.chart) z.val v +
          B z.val v (localLift E C T z.val) =
        C.fiberIsometry z (D.val T (coverPoint ν C.chart z) (coverTangent ν C.chart z v))

/-- Geometric orbifold extension of the specified original connection is a goal.
It is never a hypothesis smuggled into the native connection definition. -/
def OrbifoldConnectionGoal (ν : ℕ) (omega : ℝ) (J : Geometry E)
    (A : E.NativeConnection) (D : NativeAdjointConnection E J A) : Prop :=
  ∃ L : OrbifoldAtlas E ν omega, ∀ s : Completion.Surface d,
    ∃ B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel,
      CoverConnectionCondition E (L.charts s) J A D B



/-- Covariant tensor on the genuine adjoint fibers. Degree one is an adjoint
one-form; alternating two-forms embed in degree two without changing the lift. -/
abbrev CovariantTensor (degree : ℕ) :=
  ∀ q : ASDGeometry.Complement G,
    ContinuousMultilinearMap ℝ (fun _ : Fin degree => TangentSpace (𝓡 4) q) (Fiber E q)

/-- The actual endomorphism-valued one-form, with tangent and section slots
in precisely the order required by native CovariantDerivative.addOneForm. -/
def adjointOneForm (a : CovariantTensor E 1) (q : ASDGeometry.Complement G) :
    E.Fiber q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] E.Fiber q := by
  let L : TangentSpace (𝓡 4) q →L[ℝ] (E.Fiber q →L[ℝ] E.Fiber q) :=
    (AdjointFiber.realEndInclusion (E.Fiber q)).comp
      ((a q).toContinuousLinearMap (fun _ => 0) 0)
  exact LinearMap.toContinuousLinearMap {
    toFun s := (ContinuousLinearMap.apply ℝ (E.Fiber q) s).comp L
    map_add' s t := by ext v; simp
    map_smul' r s := by ext v; simp }

/-- Literal affine addition of the actual adjoint one-form to the given native connection.
Smoothness, SU(2) preservation and the ASD equation are later theorem obligations. -/
def addToConnection (A : E.NativeConnection) (a : CovariantTensor E 1) : E.NativeConnection := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    A.addOneForm (adjointOneForm E a)

@[simp] theorem addToConnection_apply (A : E.NativeConnection) (a : CovariantTensor E 1)
    (s : OriginalSection E) (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) :
    addToConnection E A a s q v =
      A s q v + AdjointFiber.toEnd _ (a q (fun _ => v)) (s q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  change A s q v + AdjointFiber.toEnd _
    (a q (Function.update (fun _ : Fin 1 => (0 : TangentSpace (𝓡 4) q)) 0 v)) (s q) = _
  have hfun : Function.update (fun _ : Fin 1 => (0 : TangentSpace (𝓡 4) q)) 0 v =
      (fun _ => v) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  rw [hfun]

/-- Literal orbifold tensor lift, including the true differential of the original
base cover and the deck action on every covariant tangent slot. -/
def OrbifoldSmoothTensorInChart {ν : ℕ} {omega : ℝ} (C : OrbifoldChart E ν omega)
    (degree : ℕ) (T : CovariantTensor E degree) : Prop :=
  ∃ f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin degree => Model 4) AdjointModel,
    ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν C.chart) ∧
    (∀ (z : OffAxisSource (G := G) ν C.chart) (v : Fin degree → Model 4),
      f z.val v = C.fiberIsometry z
        (T (coverPoint ν C.chart z) (fun i => coverTangent ν C.chart z (v i)))) ∧
    (∀ (k : ℤ) (z : Model 4), z ∈ ASDGeometry.uniformizingSource G ν C.chart →
      ∀ v : Fin degree → Model 4,
        f (deckCoordinates ν k z)
          (fun i => fderiv ℝ (deckCoordinates ν k) z (v i)) = C.isotropy k (f z v))

/-- This is the explicit orbifold part of the smooth tensor core. A Sobolev
construction must also impose its already fixed smooth-off-surface and finite
norm/compact-support conditions; no density or maximal-domain equality is claimed. -/
def OrbifoldSmoothTensor {ν : ℕ} {omega : ℝ} (L : OrbifoldAtlas E ν omega)
    (degree : ℕ) (T : CovariantTensor E degree) : Prop :=
  ∀ s : Completion.Surface d, OrbifoldSmoothTensorInChart E (L.charts s) degree T

end KnotHolonomy.FullContracts20261013.ASDAdjoint
