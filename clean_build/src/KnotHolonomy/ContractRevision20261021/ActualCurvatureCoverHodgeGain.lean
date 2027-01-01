import KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverBianchi
import KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverBianchiSourceTwo
import KnotHolonomy.ContractRevision20261020.NativeActualNormalHodgeGain
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierGluing

/-!
SOURCE CANDIDATE. The SAME physical curvature's actual full-cover
coefficients gain H3 from their supplied H2, the SAME cyclic Bianchi
source's H2, genuine full-source weak Bianchi, and the original normal
Hodge ASD equation. A continuous scalar representative is AE equal to
that same coefficient. No claim of pointwise continuity of the arbitrary
canonical representative or of a global physical continuous F is made.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverHodgeGain
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.ActualCurvatureNormalLift
open KnotHolonomy.ContractRevision20261021.ActualCurvatureCanonicalCover
open KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverFourierTwo
open KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverBianchiSourceTwo
open KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverBianchi
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
open KnotHolonomy.ContractRevision20261020.NativeContinuousRepresentatives

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem actualCoverCurvature_localFourier_three_neighborhood
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z₀ : Model 4)
    (hz₀ : z₀ ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z₀ ∈ Q ∧
      Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart ∧
      ∀ index : Fin 2 → Fin 4, nativeLocalFourierSobolev Q
        (nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (actualCoverCurvature S hS s u) index out) 3 := by
  let U : Set (Model 4) :=
    ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  have hU : IsOpen U :=
    ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  let f : Fin 4 → Fin 4 → Model 4 → ℝ := fun i j =>
    nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (actualCoverCurvature S hS s u) ![i,j] out
  let source : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ := fun i j k =>
    actualCoverBianchiSource S hS s u i j k out
  have hf : ∀ i j, nativeLocalFourierSobolev U (f i j) 2 := fun i j =>
    actualCoverCurvature_localFourier_two S hS q₀ s u ![i,j] out
  have hs : ∀ i j k, nativeLocalFourierSobolev U (source i j k) 2 := fun i j k =>
    actualCoverBianchiSource_localFourier_two S hS q₀ s u i j k out
  obtain ⟨Q, hQ, hzQ, hQU, hgain⟩ := nativeActualNormalHodge_local_gain_two_to_three
    S hS s z₀ U hU (fun _ hz => hz) hz₀ f source hf hs
    (fun i z _ => actualCoverCurvature_coefficient_diagonal S hS s u
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis i out z)
    (fun i j z _ => actualCoverCurvature_coefficient_skew S hS s u
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis i j out z)
    (actualCoverCurvature_asd_coefficients S hS q₀ s u
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis out)
    (fun i j k test ht hc hsub =>
      actualCoverCurvature_bianchi_test_identity S hS q₀ s u i j k out test ht hc hsub)
  refine ⟨Q, hQ, hzQ, hQU, ?_⟩
  intro index
  have hi : index = ![index 0, index 1] := by
    funext l
    fin_cases l <;> rfl
  rw [hi]
  exact hgain (index 0) (index 1)

theorem actualCoverCurvature_coefficient_continuous_representative
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (index : Fin 2 → Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart;
    ∃ R : Model 4 → ℝ, ContinuousOn R U ∧
      nativeModelScalarTensorCoefficient KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (actualCoverCurvature S hS s u) index out =ᵐ[volume.restrict U] R := by
  dsimp only
  apply nativeContinuousRepresentative_glue volume
  intro x
  obtain ⟨Q, hQ, hxQ, hQU, hreg⟩ :=
    actualCoverCurvature_localFourier_three_neighborhood S hS q₀ s u x.val x.property out
  obtain ⟨V, hV, hxV, hVQ, R, hR, heq, hbound⟩ :=
    nativeLocalFourierSobolev_neighborhood_continuous_representative Q hQ _ 3 (by norm_num)
      (hreg index) x.val hxQ
  exact ⟨V, hV, hxV, hVQ.trans hQU, R, hR, heq⟩

#print axioms actualCoverCurvature_localFourier_three_neighborhood
#print axioms actualCoverCurvature_coefficient_continuous_representative
end KnotHolonomy.ContractRevision20261021.ActualCurvatureCoverHodgeGain
