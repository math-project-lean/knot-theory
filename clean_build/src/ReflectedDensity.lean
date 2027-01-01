import ReflectTrace
noncomputable section
namespace Knot036.Gaussian
open Knot036.Chart
open KnotHolonomy.FullContracts20261013
open FloerObjects
open ASDGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry
open EndpointIndexContracts
open ASDNormalConventions
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P030Original
open P026OriginalContext
open scoped Matrix BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1350000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
universe u




variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)
  (hn : 0 < n)
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (i : Q.D7.native.Chart)
  (z : E4) (w : Fin 4 → E4)

variable (b : Module.Basis (Fin 3) ℝ (GG28Construction.selectedFibre x d n S hS hAb anchor hn Q.D7 i))



local notation "F" => actualSix x d n S hS hAb pos anchor hn Q hR i z w b
local notation "q6" => quarterCurvatureSix x d n S hS hAb pos anchor hn Q hR i z w
local notation "a₀" => (((4 * Real.pi) ^ 2)⁻¹ : ℝ)

theorem reflected_identity
    (F' : Fin 6 → Matrix (Fin 3) (Fin 3) ℝ) (hT : ∀ k, Matrix.trace (F' k) = 0) (A B : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hA : ∀ k, Matrix.trace (A k) = 0) (hB : ∀ k, Matrix.trace (B k) = 0)
    (J K J₀ K₀ : Jet (Fin 4 × Fin 3))
    (ds : AffineTwist J J₀ (sourceSymbolCurvature A B) F')
    (dt : AffineTwist K K₀ (reflectAction (targetSymbolCurvature A B)) F')
    (hSecond : ∀ j k, (∑ u, (J.second 3 u u j k - J₀.second 3 u u j k)) =
      ∑ u, (K.second 3 u u j k - K₀.second 3 u u j k))
    (hFirst : ∀ j, (∑ u, (J.first 3 u u j - J₀.first 3 u u j)) =
      ∑ u, (K.first 3 u u j - K₀.first 3 u u j))
    (hPotential : (∑ u, (J.potential 2 u u - J₀.potential 2 u u)) =
      ∑ u, (K.potential 2 u u - K₀.potential 2 u u))
    {U V U₀ V₀ : ℕ → KernelMatrix (Fin 4 × Fin 3)}
    (hu : matrixSolved J.correct a₀ U) (hv : matrixSolved K.correct a₀ V)
    (hu₀ : matrixSolved J₀.correct a₀ U₀) (hv₀ : matrixSolved K₀.correct a₀ V₀) :
    tracePoly (U 4 - U₀ 4) - tracePoly (V 4 - V₀ 4) =
      MvPolynomial.C ((1 / (2 * Real.pi ^ 2)) * ∑ i, Matrix.trace (A i * B i)) := by
  rw [source_symbol_curvature_eq] at ds
  rw [target_symbol_curvature_eq] at dt
  have hs := ds.formula hT (source_curvature_color_trace A B hA hB)
    (source_curvature_symbol_trace A B) hu hu₀
  have ht := dt.formula hT (reflectAction_colour _ (target_curvature_color_trace A B hA hB))
    (reflectAction_spin _ (target_curvature_symbol_trace A B)) hv hv₀
  rw [reflectAction_square] at ht
  rw [tracePoly_correct_three_sub_eq J K J₀ K₀ a₀ hSecond hFirst hPotential] at hs
  rw [fourth_twist hs ht, curvature_trace_density]

#print axioms reflected_identity

theorem reflected_eight
    (J K J₀ K₀ : Jet (Fin 4 × Fin 3))
    (ds : AffineTwist J J₀ (sourceSymbolCurvature (firstBlock F) (lastBlock F)) F)
    (dt : AffineTwist K K₀ (reflectAction (targetSymbolCurvature (firstBlock F) (lastBlock F))) F)
    (hSecond : ∀ j k, (∑ u, (J.second 3 u u j k - J₀.second 3 u u j k)) =
      ∑ u, (K.second 3 u u j k - K₀.second 3 u u j k))
    (hFirst : ∀ j, (∑ u, (J.first 3 u u j - J₀.first 3 u u j)) =
      ∑ u, (K.first 3 u u j - K₀.first 3 u u j))
    (hPotential : (∑ u, (J.potential 2 u u - J₀.potential 2 u u)) =
      ∑ u, (K.potential 2 u u - K₀.potential 2 u u))
    {U V U₀ V₀ : ℕ → KernelMatrix (Fin 4 × Fin 3)}
    (hu : matrixSolved J.correct a₀ U) (hv : matrixSolved K.correct a₀ V)
    (hu₀ : matrixSolved J₀.correct a₀ U₀) (hv₀ : matrixSolved K₀.correct a₀ V₀) :
    diagonalCoeff U 4 - diagonalCoeff V 4 -
      (diagonalCoeff U₀ 4 - diagonalCoeff V₀ 4) =
      8 * ((1/(8 * Real.pi^2)) * (q6)) := by
  have hTr := actualSix_trace x d n S hS hAb pos anchor hn Q hR i z w b
  have hA (j : Fin 3) : (firstBlock F j).trace = 0 := by
    fin_cases j
    · exact hTr 0
    · exact hTr 1
    · exact hTr 2
  have hB (j : Fin 3) : (lastBlock F j).trace = 0 := by
    fin_cases j
    · exact hTr 3
    · exact hTr 4
    · exact hTr 5
  have he := reflected_identity F hTr (firstBlock F) (lastBlock F) hA hB J K J₀ K₀ ds dt
      hSecond hFirst hPotential hu hv hu₀ hv₀
  rw [actual_eight x d n S hS hAb pos anchor hn Q hR i z w b] at he
  have hval := congrArg (MvPolynomial.eval (0 : Fin 4 → ℝ)) he
  rw [tracePoly_sub,tracePoly_sub] at hval
  simp only [map_sub, tracePoly, map_sum, MvPolynomial.eval_C] at hval
  rw [sub_sub_sub_comm]
  exact hval

#print axioms reflected_eight
end Knot036.Gaussian
end
