import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26Readback
import Mathlib.Data.ZMod.Basic
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open Geometry.GG16 Geometry.GG17
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open scoped Matrix
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ} (C : OrbifoldChart E nu omega)



theorem originalModelBracket_matrix (a b : AdjointModel) :
    modelMatrix (actualModelBracket a b) = modelMatrix a * modelMatrix b - modelMatrix b * modelMatrix a := by
  rw [modelMatrix_eq_operatorMatrix,actualModelBracket_toEnd,
    original_operatorMatrix_commutator,←modelMatrix_eq_operatorMatrix,←modelMatrix_eq_operatorMatrix]

theorem originalIntegerIsotropy_bracket (k : ℤ) (a b : AdjointModel) :
    C.isotropy k (actualModelBracket a b) = actualModelBracket (C.isotropy k a) (C.isotropy k b) := by
  apply nativeToActual_injective
  apply Subtype.ext
  change modelMatrix (C.isotropy k (actualModelBracket a b)) =
    modelMatrix (actualModelBracket (C.isotropy k a) (C.isotropy k b))
  rw [original_isotropy_modelMatrix,originalModelBracket_matrix,originalModelBracket_matrix,
    original_isotropy_modelMatrix,original_isotropy_modelMatrix]
  let U : Matrix2 := (deckGauge C.ell (deckCircle nu k) : Matrix2)
  let V : Matrix2 := (originalInverseDeckGauge nu C.ell k : Matrix2)
  have hVU : V*U=1 := by
    dsimp [V,U]
    rw [originalInverseDeckGauge_matrix,original_deckGauge_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rankTwoGauge,rankTwoInverse,Matrix.mul_apply,Fin.sum_univ_two,scalarRotation_ne_zero]
  have hc (A B : Matrix2) : (U*A*V)*(U*B*V)=U*(A*B)*V := by
    calc
      _ = U*A*(V*U)*B*V := by noncomm_ring
      _ = _ := by rw [hVU]; noncomm_ring
  change U*(modelMatrix a*modelMatrix b-modelMatrix b*modelMatrix a)*V =
    (U*modelMatrix a*V)*(U*modelMatrix b*V)-(U*modelMatrix b*V)*(U*modelMatrix a*V)
  rw [hc,hc]
  noncomm_ring

theorem originalFiniteIsometry_bracket (k : ZMod nu) (a b : AdjointModel) :
    originalFiniteIsometry E C k (actualModelBracket a b) =
      actualModelBracket (originalFiniteIsometry E C k a) (originalFiniteIsometry E C k b) := by
  have hk : ((k.cast : ℤ) : ZMod nu) = k := ZMod.intCast_zmod_cast k
  rw [←hk,originalFiniteIsometry_intCast]
  exact originalIntegerIsotropy_bracket E C _ a b

theorem originalFiniteIsometry_volume (k : ZMod nu) (a b c : AdjointModel) :
    originalNativeVolume (originalFiniteIsometry E C k a)
      (originalFiniteIsometry E C k b) (originalFiniteIsometry E C k c) =
      originalNativeVolume a b c := by
  have h := originalFiniteIsometry_metric E C k (actualModelBracket a b) c
  rw [originalFiniteIsometry_bracket,originalNative_bracket_volume,originalNative_bracket_volume] at h
  linarith

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.originalIntegerIsotropy_bracket
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.originalFiniteIsometry_bracket
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26.originalFiniteIsometry_volume
