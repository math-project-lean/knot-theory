import I07OriginalAdjointOrientation

/-! Descent of the original integer isotropy to the same finite deck group.
The conjugation, bracket and orientation equations are proved from the
original OrbifoldChart fields; no geometric identification is postulated. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalAdjointIsotropy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open I07OriginalAdjointAlgebra I07OriginalAdjointOrientation
open Geometry.GG17
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ} (C : OrbifoldChart E nu omega)

/-- The original integer isotropy, bundled without replacing its action. -/
def originalIntegerAction : ℤ →+ Additive (AdjointModel ≃ₗᵢ[ℝ] AdjointModel) where
  toFun k := Additive.ofMul (C.isotropy k)
  map_zero' := by
    change C.isotropy 0 = LinearIsometryEquiv.refl ℝ AdjointModel
    exact C.isotropy_zero
  map_add' k l := by
    change C.isotropy (k+l) = C.isotropy k * C.isotropy l
    apply LinearIsometryEquiv.ext
    intro a
    exact C.isotropy_add k l a

theorem originalIntegerAction_order : originalIntegerAction E C (nu : ℤ) = 0 := by
  change C.isotropy (nu : ℤ) = LinearIsometryEquiv.refl ℝ AdjointModel
  apply LinearIsometryEquiv.ext
  intro a
  exact C.isotropy_order a

/-- Finite descent of the SAME original action. The eventual chosen physical
initial-fibre conjugation and full boundary matching are separate GG25 inputs. -/
def originalCyclicAction : ZMod nu →+ Additive (AdjointModel ≃ₗᵢ[ℝ] AdjointModel) :=
  ZMod.lift nu ⟨originalIntegerAction E C, originalIntegerAction_order E C⟩

def originalFiniteIsometry (k : ZMod nu) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  Additive.toMul (originalCyclicAction E C k)

theorem originalFiniteIsometry_zero :
    originalFiniteIsometry E C 0 = LinearIsometryEquiv.refl ℝ AdjointModel := by
  exact congrArg Additive.toMul (map_zero (originalCyclicAction E C))

theorem originalFiniteIsometry_add (k l : ZMod nu) (a : AdjointModel) :
    originalFiniteIsometry E C (k+l) a =
      originalFiniteIsometry E C k (originalFiniteIsometry E C l a) := by
  have h := congrArg Additive.toMul (map_add (originalCyclicAction E C) k l)
  exact congrArg (fun F : AdjointModel ≃ₗᵢ[ℝ] AdjointModel => F a) h

theorem originalFiniteIsometry_intCast (k : ℤ) :
    originalFiniteIsometry E C (k : ZMod nu) = C.isotropy k := by
  exact congrArg Additive.toMul (ZMod.lift_coe nu
    ⟨originalIntegerAction E C, originalIntegerAction_order E C⟩ k)

theorem originalFiniteIsometry_generator : originalFiniteIsometry E C 1 = C.isotropy 1 := by
  simpa using originalFiniteIsometry_intCast E C (1 : ℤ)

theorem originalFiniteIsometry_full_order (a : AdjointModel) :
    originalFiniteIsometry E C (nu : ZMod nu) a = a := by
  simp only [ZMod.natCast_self,originalFiniteIsometry_zero]
  rfl

theorem originalFiniteIsometry_metric (k : ZMod nu) (a b : AdjointModel) :
    inner ℝ (originalFiniteIsometry E C k a) (originalFiniteIsometry E C k b) = inner ℝ a b :=
  (originalFiniteIsometry E C k).inner_map_map a b

theorem originalFiniteIsometry_inverse (k : ZMod nu) (a : AdjointModel) :
    originalFiniteIsometry E C (-k) (originalFiniteIsometry E C k a) = a := by
  rw [←originalFiniteIsometry_add,neg_add_cancel,originalFiniteIsometry_zero]
  rfl


theorem originalModelBracket_matrix (a b : AdjointModel) :
    modelMatrix (actualModelBracket a b) = modelMatrix a * modelMatrix b - modelMatrix b * modelMatrix a := by
  rw [modelMatrix_eq_operatorMatrix, actualModelBracket_toEnd,
    original_operatorMatrix_commutator, ← modelMatrix_eq_operatorMatrix, ← modelMatrix_eq_operatorMatrix]

theorem originalIntegerIsotropy_bracket (k : ℤ) (a b : AdjointModel) :
    C.isotropy k (actualModelBracket a b) = actualModelBracket (C.isotropy k a) (C.isotropy k b) := by
  apply nativeToActual_injective
  apply Subtype.ext
  change modelMatrix (C.isotropy k (actualModelBracket a b)) =
    modelMatrix (actualModelBracket (C.isotropy k a) (C.isotropy k b))
  rw [original_isotropy_modelMatrix, originalModelBracket_matrix, originalModelBracket_matrix,
    original_isotropy_modelMatrix, original_isotropy_modelMatrix]
  let U : Matrix2 := (deckGauge C.ell (deckCircle nu k) : Matrix2)
  let V : Matrix2 := (originalInverseDeckGauge nu C.ell k : Matrix2)
  have hVU : V * U = 1 := by
    dsimp [V, U]
    rw [originalInverseDeckGauge_matrix, original_deckGauge_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rankTwoGauge, rankTwoInverse, Matrix.mul_apply, Fin.sum_univ_two, scalarRotation_ne_zero]
  have hc (A B : Matrix2) : (U*A*V)*(U*B*V)=U*(A*B)*V := by
    calc
      _ = U*A*(V*U)*B*V := by noncomm_ring
      _ = _ := by rw [hVU]; noncomm_ring
  change U*(modelMatrix a*modelMatrix b-modelMatrix b*modelMatrix a)*V =
    (U*modelMatrix a*V)*(U*modelMatrix b*V)-(U*modelMatrix b*V)*(U*modelMatrix a*V)
  rw [hc, hc]
  noncomm_ring

theorem originalFiniteIsometry_bracket (k : ZMod nu) (a b : AdjointModel) :
    originalFiniteIsometry E C k (actualModelBracket a b) =
      actualModelBracket (originalFiniteIsometry E C k a) (originalFiniteIsometry E C k b) := by
  have hk : ((k.cast : ℤ) : ZMod nu) = k := ZMod.intCast_zmod_cast k
  rw [← hk, originalFiniteIsometry_intCast]
  exact originalIntegerIsotropy_bracket E C _ a b

theorem originalFiniteIsometry_orientation (k : ZMod nu) (v : Fin 3 → AdjointModel) :
    orientation (fun j => originalFiniteIsometry E C k (v j)) = orientation v := by
  have h := originalFiniteIsometry_metric E C k (actualModelBracket (v 0) (v 1)) (v 2)
  rw [originalFiniteIsometry_bracket] at h
  have hL := orientation_bracket (fun j => originalFiniteIsometry E C k (v j))
  have hR := orientation_bracket v
  linarith

theorem originalFiniteIsometry_val (a : ZMod nu) :
    originalFiniteIsometry E C a = C.isotropy (a.val : ℤ) := by
  let _ : NeZero nu := ⟨ne_of_gt C.positive_order⟩
  have h : ((a.val : ℤ) : ZMod nu) = a := by
    simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val a
  calc
    originalFiniteIsometry E C a = originalFiniteIsometry E C ((a.val : ℤ) : ZMod nu) := congrArg _ h.symm
    _ = C.isotropy (a.val : ℤ) := originalFiniteIsometry_intCast E C _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalAdjointIsotropy

open KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalAdjointIsotropy
#print axioms originalFiniteIsometry_bracket
#print axioms originalFiniteIsometry_orientation
