import KnotHolonomy.ProofExecution20261113.OriginalTheActualNormalizedLoopColumnsReadTheSameReferenceAndEveryCoreIncrement
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open private originalFiberSmooth from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private complexLeibniz_local complex_smul_section_at constantCLM_mvfderiv from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private normalizedActualAdjoint_read_smoothAt basis₂_linear_read from
  KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalTheActualNormalizedLoopColumnsReadTheSameReferenceAndEveryCoreIncrement
set_option maxHeartbeats 65000000
set_option maxRecDepth 55000
set_option synthInstance.maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheNormalizedLoopFrameReadsTheTrueReferenceDerivativeAndEveryCoreInTheSameCoordinates

universe u

section

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)

/-- Conjugation is evaluated on the actual fiber vector. In particular we
can use this for a basis column and also for its covariant derivative. -/
private theorem read_action
    (q : P S) (D : ASDAdjoint.Fiber S.bundle q) (x : S.bundle.Fiber q) :
    let R := restrictedFrame S.bundle X.frameChart q
    let U := normalizedActualAdjointFrame S.bundle X.frameChart q
    R (ASDAdjoint.AdjointFiber.toEnd _ D x) =
      ASDAdjoint.AdjointFiber.toEnd SU2Model (U D) (R x) := by
  intro R U
  have hconj : ASDAdjoint.AdjointFiber.toEnd SU2Model (U D) =
      ASDAdjoint.conjugateInFrame S.bundle q R D :=
    congrFun
      (AdjointUnitaryConjugation.adjointConjugation_full_value S.bundle q R) D
  rw [hconj]
  change R (ASDAdjoint.AdjointFiber.toEnd _ D x) =
    R (ASDAdjoint.AdjointFiber.toEnd _ D (R.symm (R x)))
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- Differentiate a column expansion given only as a germ. The coefficients
need to be smooth only on the open frame domain. In particular the section
on the left does not require an extra global smoothness hypothesis. -/
private theorem differentiate_expansion
    (q : P S) (hq : q ∈ complementFrameDomain S.bundle X.frameChart)
    (χ : P S → ℝ)
    (hcols : ∀ j, ASDConfiguration.SmoothSection S.bundle
      (cutColumn S.bundle X.frameChart χ j))
    (σ : ASDConfiguration.Section S.bundle)
    (f : Fin 2 → P S → ℂ)
    (hgerm : ∀ᶠ p in 𝓝 q, σ p =
      ∑ k : Fin 2, f k p • cutColumn S.bundle X.frameChart χ k p) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (∀ k, ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (f k)
      (complementFrameDomain S.bundle X.frameChart)) →
    ∀ v : TangentSpace (𝓡 4) q,
      let c := cutColumn S.bundle X.frameChart χ
      S.reference.val.val σ q v =
        ∑ k : Fin 2, (f k q • S.reference.val.val (c k) q v +
          mvfderiv (𝓡 4) (f k) q v • c k q) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := originalFiberSmooth S.bundle
  intro hf v c
  let W := complementFrameDomain S.bundle X.frameChart
  have hW : IsOpen W := complementFrameDomain_open S.bundle X.frameChart
  let s (k : Fin 2) : ASDConfiguration.Section S.bundle := fun p => f k p • c k p
  have hs (k : Fin 2) :
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun p => (⟨p,s k p⟩ : TotalSpace SU2Model S.bundle.Fiber)) q :=
    complex_smul_section_at S.bundle (f k) (c k) q
      ((hf k q hq).contMDiffAt (hW.mem_nhds hq)) (hcols k).contMDiffAt
  have hsum :
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun p => (⟨p,(s 0 + s 1) p⟩ : TotalSpace SU2Model S.bundle.Fiber)) q :=
    (hs 0).add_section (hs 1)
  have heq : ∀ᶠ p in 𝓝 q, σ p = (s 0 + s 1) p := by
    filter_upwards [hgerm] with p hp
    rw [hp, Fin.sum_univ_two]
    rfl
  have hσ :
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun p => (⟨p,σ p⟩ : TotalSpace SU2Model S.bundle.Fiber)) q := by
    apply hsum.congr_of_eventuallyEq
    filter_upwards [heq] with p hp
    simp only [hp]
  have hlocal : S.reference.val.val σ q =
      S.reference.val.val (s 0 + s 1) q :=
    S.reference.val.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hσ.mdifferentiableAt (by simp)) (hsum.mdifferentiableAt (by simp))
      Filter.univ_mem heq
  have hadd : S.reference.val.val (s 0 + s 1) q =
      S.reference.val.val (s 0) q + S.reference.val.val (s 1) q :=
    S.reference.val.val.isCovariantDerivativeOnUniv.add
      ((hs 0).mdifferentiableAt (by simp))
      ((hs 1).mdifferentiableAt (by simp)) (Set.mem_univ q)
  have hprod (k : Fin 2) :
      S.reference.val.val (s k) q v =
        f k q • S.reference.val.val (c k) q v +
          mvfderiv (𝓡 4) (f k) q v • c k q :=
    complexLeibniz_local S.bundle S.reference W hW (f k) (c k)
      (hf k) (hcols k).contMDiffOn q hq v
  rw [hlocal, hadd, _root_.add_apply, hprod 0, hprod 1,
    Fin.sum_univ_two]

/-- Evaluate the first term in the induced connection. The left factor of
the matrix product is the reference matrix since differentiation acts on
the output columns of T. The scalar derivatives are read by real CLMs. -/
private theorem derivative_of_action
    (q : P S) (hq : q ∈ complementFrameDomain S.bundle X.frameChart)
    (χ : P S → ℝ)
    (hcols : ∀ j, ASDConfiguration.SmoothSection S.bundle
      (cutColumn S.bundle X.frameChart χ j))
    (hχ : χ =ᶠ[𝓝 q] (fun _ => 1))
    (T : ASDAdjoint.Section S.bundle)
    (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let R := restrictedFrame S.bundle X.frameChart
    let U := normalizedActualAdjointFrame S.bundle X.frameChart
    let t := fun p => U p (T p)
    let c := cutColumn S.bundle X.frameChart χ
    ∀ (v : TangentSpace (𝓡 4) q) (i j : Fin 2),
      R q (S.reference.val.val
        (fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p) (c j p)) q v) i =
      (cutColumnMatrix S.bundle X.frameChart χ S.reference q v *
        ASDAdjoint.modelMatrix (t q) +
        ASDAdjoint.modelMatrix (mvfderiv (𝓡 4) t q v)) i j := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  intro R U t c v i j
  let W := complementFrameDomain S.bundle X.frameChart
  let B := cutColumnMatrix S.bundle X.frameChart χ S.reference q v
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  let σ : ASDConfiguration.Section S.bundle :=
    fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p) (c j p)
  let f (k : Fin 2) (p : P S) := ASDAdjoint.modelMatrix (t p) k j
  have hplateau (p : P S) (hp : χ p = 1) (k : Fin 2) :
      R p (c k p) = e k := by
    change R p (χ p • (R p).symm (e k)) = e k
    rw [hp, one_smul, LinearIsometryEquiv.apply_symm_apply]
  have hgerm : ∀ᶠ p in 𝓝 q, σ p = ∑ k : Fin 2, f k p • c k p := by
    filter_upwards [hχ] with p hp
    apply (R p).injective
    have hact : R p (σ p) =
        ASDAdjoint.AdjointFiber.toEnd SU2Model (t p) (R p (c j p)) :=
      read_action S X p (T p) (c j p)
    rw [hact, hplateau p hp j, map_sum]
    let y := ASDAdjoint.AdjointFiber.toEnd SU2Model (t p) (e j)
    calc
      y = ∑ k : Fin 2, y k • e k := (basis₂_linear_read y).symm
      _ = ∑ k : Fin 2, R p (f k p • c k p) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [map_smul,hplateau p hp k]
        rfl
  have ht (p : P S) (hp : p ∈ W) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞ t p :=
    normalizedActualAdjoint_read_smoothAt S.bundle S.adjoint X.frameChart
      p hp T (hT p)
  let entry (k : Fin 2) : ASDAdjoint.AdjointModel →L[ℝ] ℂ :=
    ({ toFun := fun z => ASDAdjoint.modelMatrix z k j
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } :
      ASDAdjoint.AdjointModel →ₗ[ℝ] ℂ).toContinuousLinearMap
  have hf (k : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℂ) ∞ (f k) W := by
    intro p hp
    exact ((entry k).contMDiff.contMDiffAt.comp p (ht p hp)).contMDiffWithinAt
  have hdf (k : Fin 2) : mvfderiv (𝓡 4) (f k) q v =
      ASDAdjoint.modelMatrix (mvfderiv (𝓡 4) t q v) k j := by
    have h := constantCLM_mvfderiv (G := S.completion) (entry k) t q
      ((ht q hq).mdifferentiableAt (by simp))
    exact congrFun (congrArg DFunLike.coe h) v
  have hδ (k : Fin 2) : R q (c k q) i = if i = k then 1 else 0 := by
    rw [hplateau q hχ.self_of_nhds k]
    simp [e,EuclideanSpace.basisFun_apply,PiLp.single_apply]
  have hD := differentiate_expansion S X q hq χ hcols σ f hgerm hf v
  let D := ASDAdjoint.modelMatrix (mvfderiv (𝓡 4) t q v)
  calc
    R q (S.reference.val.val σ q v) i =
        ∑ k : Fin 2, (f k q * B i k + D k j * (if i = k then 1 else 0)) := by
      rw [hD, map_sum]
      let l : SU2Model →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin 2 => ℂ) i
      change l (∑ k : Fin 2, R q (f k q • S.reference.val.val (c k) q v +
        mvfderiv (𝓡 4) (f k) q v • c k q)) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      change R q (f k q • S.reference.val.val (c k) q v +
        mvfderiv (𝓡 4) (f k) q v • c k q) i = _
      rw [hdf k, map_add, map_smul, map_smul, PiLp.add_apply,
        PiLp.smul_apply, PiLp.smul_apply, hδ k]
      rfl
    _ = (B * ASDAdjoint.modelMatrix (t q) + D) i j := by
      rw [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro k _
        exact mul_comm _ _
      · simp [mul_ite, Finset.sum_ite_eq]

/-- The second term uses the other product order. Expand the derivative
of the j-th column in the orthonormal basis at q and apply the transformed
endomorphism to each vector of that expansion. -/
private theorem action_on_derivative
    (q : P S) (χ : P S → ℝ) (T : ASDAdjoint.Section S.bundle) :
    letI := S.completion.ambientCharts
    let R := restrictedFrame S.bundle X.frameChart
    let U := normalizedActualAdjointFrame S.bundle X.frameChart
    let c := cutColumn S.bundle X.frameChart χ
    ∀ (v : TangentSpace (𝓡 4) q) (i j : Fin 2),
      R q (ASDAdjoint.AdjointFiber.toEnd _ (T q)
        (S.reference.val.val (c j) q v)) i =
      (ASDAdjoint.modelMatrix (U q (T q)) *
        cutColumnMatrix S.bundle X.frameChart χ S.reference q v) i j := by
  let := S.completion.ambientCharts
  intro R U c v i j
  let z := S.reference.val.val (c j) q v
  let y := R q z
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  let L := ASDAdjoint.AdjointFiber.toEnd SU2Model (U q (T q))
  let B := cutColumnMatrix S.bundle X.frameChart χ S.reference q v
  let A := ASDAdjoint.modelMatrix (U q (T q))
  have hread : R q (ASDAdjoint.AdjointFiber.toEnd _ (T q) z) = L y :=
    read_action S X q (T q) z
  have hy : (∑ k : Fin 2, y k • e k) = y :=
    basis₂_linear_read y
  have hsum : L y = ∑ k : Fin 2, y k • L (e k) := by
    calc
      L y = L (∑ k : Fin 2, y k • e k) := congrArg L hy.symm
      _ = ∑ k : Fin 2, y k • L (e k) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [map_smul]
  let l : SU2Model →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin 2 => ℂ) i
  calc
    R q (ASDAdjoint.AdjointFiber.toEnd _ (T q) z) i = L y i := by
      rw [hread]
    _ = l (∑ k : Fin 2, y k • L (e k)) := congrArg l hsum
    _ = ∑ k : Fin 2, A i k * B k j := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      change (y k • L (e k)) i = A i k * B k j
      rw [PiLp.smul_apply]
      exact mul_comm (B k j) (A i k)
    _ = (A * B) i j := by rw [Matrix.mul_apply]

/-- Test the defining action of the native adjoint derivative. The same
reference read is used on both sides of the commutator. Matrix injectivity
then gives an equality in the original adjoint model, prior to choosing any
particular perturbation of the reference. -/
private theorem read_native_adjoint
    (q : P S) (hq : q ∈ complementFrameDomain S.bundle X.frameChart)
    (χ : P S → ℝ)
    (hcols : ∀ j, ASDConfiguration.SmoothSection S.bundle
      (cutColumn S.bundle X.frameChart χ j))
    (hχ : χ =ᶠ[𝓝 q] (fun _ => 1)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let U := normalizedActualAdjointFrame S.bundle X.frameChart
    ∀ (v : TangentSpace (𝓡 4) q) (r : ASDAdjoint.AdjointModel),
      cutColumnMatrix S.bundle X.frameChart χ S.reference q v =
        ASDAdjoint.modelMatrix r →
      ∀ T : ASDAdjoint.Section S.bundle, ASDAdjoint.SmoothSection S.bundle S.adjoint T →
        let t := fun p => U p (T p)
        ContMDiffAt (𝓡 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞ t q ∧
        mvfderiv (𝓡 4) t q v + bracket r (t q) =
          U q (S.nativeAdjoint.val T q v) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  intro U v r hr T hT t
  refine ⟨normalizedActualAdjoint_read_smoothAt S.bundle S.adjoint
    X.frameChart q hq T (hT q), ?_⟩
  let R := restrictedFrame S.bundle X.frameChart
  let c := cutColumn S.bundle X.frameChart χ
  let σ (j : Fin 2) : ASDConfiguration.Section S.bundle :=
    fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p) (c j p)
  let D := S.nativeAdjoint.val T q v
  let dt := mvfderiv (𝓡 4) t q v
  let B := ASDAdjoint.modelMatrix r
  let C := ASDAdjoint.modelMatrix (t q)
  let F := ASDAdjoint.modelMatrix dt
  have happly (j : Fin 2) :
      ASDAdjoint.AdjointFiber.toEnd _ D (c j q) =
        S.reference.val.val (σ j) q v -
          ASDAdjoint.AdjointFiber.toEnd _ (T q) (S.reference.val.val (c j) q v) :=
    S.nativeAdjoint.property.2 T (c j) hT (hcols j) q v
  have hc (j : Fin 2) : R q (c j q) = EuclideanSpace.basisFun (Fin 2) ℂ j := by
    let e := EuclideanSpace.basisFun (Fin 2) ℂ j
    have hχq : χ q = 1 := hχ.self_of_nhds
    change R q (χ q • (R q).symm e) = e
    rw [hχq, one_smul, LinearIsometryEquiv.apply_symm_apply]
  have hD (i j : Fin 2) :
      ASDAdjoint.modelMatrix (U q D) i j =
        R q (ASDAdjoint.AdjointFiber.toEnd _ D (c j q)) i := by
    have h := read_action S X q D (c j q)
    change R q (ASDAdjoint.AdjointFiber.toEnd _ D (c j q)) =
      ASDAdjoint.AdjointFiber.toEnd SU2Model (U q D) (R q (c j q)) at h
    rw [hc j] at h
    exact congrArg (fun z : SU2Model => z i) h.symm
  have hfirst (i j : Fin 2) :
      R q (S.reference.val.val (σ j) q v) i = (B * C + F) i j := by
    have h := derivative_of_action S X q hq χ hcols hχ T hT v i j
    rw [hr] at h
    exact h
  have hsecond (i j : Fin 2) :
      R q (ASDAdjoint.AdjointFiber.toEnd _ (T q)
        (S.reference.val.val (c j) q v)) i = (C * B) i j := by
    have h := action_on_derivative S X q χ T v i j
    rw [hr] at h
    exact h
  have hmatrix : ASDAdjoint.modelMatrix (U q D) = B * C + F - C * B := by
    ext i j
    rw [hD i j, happly j, map_sub, PiLp.sub_apply, hfirst i j, hsecond i j]
    rfl
  obtain ⟨hinj,_,hadd,hbracket,_⟩ :=
    the_original_adjoint_rows_read_the_same_unitary_matrix
  apply hinj
  rw [hadd, hbracket]
  change F + (B * C - C * B) = ASDAdjoint.modelMatrix (U q D)
  rw [hmatrix, ← add_sub_assoc, add_comm F]

end

theorem the_actual_normalized_adjoint_section_differentiates_by_the_very_reference_read_by_all_loop_columns :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let R := restrictedFrame E X.frameChart
    let good := fun (q : P S) (χ : P S → ℝ) =>
      (∀ j, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart χ j)) ∧
      χ =ᶠ[𝓝 q] (fun _ => 1)
    let U := fun q => normalizedActualAdjointFrame E X.frameChart q
    ∀ q ∈ originalWholeLoopImage S X,
      q ∈ complementFrameDomain E X.frameChart ∧
      ∀ v : TangentSpace (𝓡 4) q, ∃ r : ASDAdjoint.AdjointModel,
        (∀ (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
          let t := fun p => U p (T p)
          ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel) ∞ t q ∧
          mvfderiv (𝓡 4) t q v + bracket r (t q) = U q (S.nativeAdjoint.val T q v)) ∧
        ∀ χ, good q χ →
          cutColumnMatrix E X.frameChart χ S.reference q v = ASDAdjoint.modelMatrix r ∧
          ∀ (a : ConnectionCore S) (A : ASDConfiguration.SmoothSU2Connection E),
            A.val.val = coreConnection S a →
            cutColumnMatrix E X.frameChart χ A q v =
              ASDAdjoint.modelMatrix (r + AdjointUnitaryConjugation.adjointConjugation E q (R q)
                (a.val.val q ![v])) := by
  intro Knot disk ν omega S X
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro R good U q hq
  obtain ⟨hdomain,⟨χ,hχ⟩,hread⟩ :=
    at_every_loop_point_the_original_reference_and_each_actual_core_share_one_cutoff_independent_matrix_reading
      S X q hq
  refine ⟨hdomain, ?_⟩
  intro v
  obtain ⟨r,hr⟩ := hread v
  have href : cutColumnMatrix E X.frameChart χ S.reference q v =
      ASDAdjoint.modelMatrix r := (hr χ hχ).1
  refine ⟨r, ?_, hr⟩
  exact read_native_adjoint S X q hdomain χ hχ.1 hχ.2 v r href

end KnotHolonomy.ProofExecution20261113.OriginalTheNormalizedLoopFrameReadsTheTrueReferenceDerivativeAndEveryCoreInTheSameCoordinates
