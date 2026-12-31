import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.TheLocalCayleyGaugeHasAnActualInverseInTheClosedScalarGraphAndIdentityLinearPart

universe u

section

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The same small-operator test applies before and after restriction. -/
private theorem invertible_add_small [CompleteSpace Y] (L : Y →L[ℝ] Y)
    (hL : ‖L‖ < 1) : (ContinuousLinearMap.id ℝ Y + L).IsInvertible := by
  have hneg : ‖-L‖ < 1 := by simpa only [norm_neg] using hL
  have hu : IsUnit (1 + L) := by
    simpa only [sub_neg_eq_add] using
      (isUnit_one_sub_of_norm_lt_one (R := Y →L[ℝ] Y) (x := -L) hneg)
  obtain ⟨U, hU⟩ := hu
  change (1 + L).IsInvertible
  rw [← hU]
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := ↑(U⁻¹)) ?_ ?_
  · change (↑U : Y →L[ℝ] Y) * ↑(U⁻¹) = 1
    exact U.val_inv
  · change (↑(U⁻¹) : Y →L[ℝ] Y) * ↑U = 1
    exact U.inv_val

/-- Solve the restricted equation in the complete submodule, and identify its
solution with the ambient inverse by the ambient operator's injectivity. -/
private theorem inverse_in_closed_submodule [CompleteSpace Y]
    (S : Submodule ℝ Y) (hS : IsClosed (S : Set Y)) (e : Y) (he : e ∈ S)
    (L : Y →L[ℝ] Y) (hL : ‖L‖ < 1) (hLS : ∀ y ∈ S, L y ∈ S)
    (hA : (ContinuousLinearMap.id ℝ Y + L).IsInvertible) :
    (ContinuousLinearMap.id ℝ Y + L).inverse e ∈ S := by
  let A := ContinuousLinearMap.id ℝ Y + L
  have hAe : A (A.inverse e) = e := (hA.inverse_apply_eq.mp rfl).symm
  let : CompleteSpace S := hS.completeSpace_coe
  let Ls : S →L[ℝ] S :=
    (L.domRestrict S).codRestrict S (fun y => hLS y y.property)
  have hLs : ‖Ls‖ ≤ ‖L‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    change ‖L (y : Y)‖ ≤ ‖L‖ * ‖(y : Y)‖
    exact L.le_opNorm y
  have hAs := invertible_add_small Ls (hLs.trans_lt hL)
  obtain ⟨y, hy⟩ := hAs.bijective.surjective ⟨e, he⟩
  have hAy : A (y : Y) = e := congrArg (fun z : S => (z : Y)) hy
  have hy_eq : A.inverse e = (y : Y) := hA.bijective.injective (hAe.trans hAy.symm)
  change A.inverse e ∈ S
  rw [hy_eq]
  exact y.property

/-- The numerator of the denominator correction is quadratic in the three
coordinates, so each term has vanishing first derivative at the origin. -/
private theorem quadratic_at_zero (P : Y →L[ℝ] Y →L[ℝ] Y) :
    let t := fun (x : Fin 3 → Y) => (1 / 4 : ℝ) • ∑ i, P (x i) (x i)
    t 0 = 0 ∧ ContDiff ℝ 1 t ∧ HasFDerivAt (𝕜 := ℝ) t 0 0 := by
  let q : Fin 3 → (Fin 3 → Y) → Y := fun i x => P (x i) (x i)
  have hq (i : Fin 3) : ContDiff ℝ 1 (q i) := by
    let p : (Fin 3 → Y) →L[ℝ] Y := ContinuousLinearMap.proj i
    exact (P.contDiff.comp p.contDiff).clm_apply p.contDiff
  have hq' (i : Fin 3) : HasFDerivAt (𝕜 := ℝ) (q i) 0 0 := by
    let p : (Fin 3 → Y) →L[ℝ] Y := ContinuousLinearMap.proj i
    have hp : HasFDerivAt (𝕜 := ℝ) (fun x => p x) p 0 := p.hasFDerivAt
    have hP : HasFDerivAt (𝕜 := ℝ) (fun x => P (p x)) (P.comp p) 0 :=
      P.hasFDerivAt.comp 0 hp
    have h := hP.clm_apply hp
    have hd : (P (p 0)).comp p + (P.comp p).flip (p 0) = 0 := by
      ext x
      simp
    rw [hd] at h
    exact h
  have hsum := HasFDerivAt.sum (fun i (_ : i ∈ Finset.univ) => hq' i)
  have hsum_eq : (∑ i, q i) = fun x => ∑ i, q i x := by
    funext x
    exact Finset.sum_apply _ _ _
  rw [hsum_eq, Finset.sum_const_zero] at hsum
  refine ⟨?_, (ContDiff.sum fun i _ => hq i).const_smul _, ?_⟩
  · simp
  · have h := hsum.const_smul (1 / 4 : ℝ)
    rw [smul_zero] at h
    exact h

/-- Smooth inversion is applied at the identity operator. Evaluation at e
preserves the vanishing derivative of the denominator. -/
private theorem denominator_at_zero [CompleteSpace Y] (P : Y →L[ℝ] Y →L[ℝ] Y)
    (e : Y) (t : (Fin 3 → Y) → Y) (ht0 : t 0 = 0) (ht : ContDiff ℝ 1 t)
    (ht' : HasFDerivAt (𝕜 := ℝ) t 0 0) :
    let D := fun x => (ContinuousLinearMap.id ℝ Y + P (t x)).inverse e
    D 0 = e ∧ ContDiffAt ℝ 1 D 0 ∧ HasFDerivAt (𝕜 := ℝ) D 0 0 := by
  let A : (Fin 3 → Y) → Y →L[ℝ] Y :=
    fun x => ContinuousLinearMap.id ℝ Y + P (t x)
  have hA0 : A 0 = ContinuousLinearMap.id ℝ Y := by simp [A, ht0]
  have hA : ContDiffAt ℝ 1 A 0 :=
    (contDiff_const.add (P.contDiff.comp ht)).contDiffAt
  have hA' : HasFDerivAt (𝕜 := ℝ) A 0 0 := by
    have h := (P.hasFDerivAt.comp 0 ht').const_add (ContinuousLinearMap.id ℝ Y)
    rw [ContinuousLinearMap.comp_zero] at h
    exact h
  let R : (Y →L[ℝ] Y) → Y →L[ℝ] Y := ContinuousLinearMap.inverse
  have hR_top : ContDiffAt ℝ ∞ R (A 0) := by
    rw [hA0]
    exact contDiffAt_map_inverse (ContinuousLinearEquiv.refl ℝ Y)
  have hR : ContDiffAt ℝ 1 R (A 0) := hR_top.of_le (by simp)
  let E : (Y →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y e
  have hD : ContDiffAt ℝ 1 (fun x => E (R (A x))) 0 :=
    E.contDiff.contDiffAt.comp 0 (hR.comp 0 hA)
  have hR' := (hR.differentiableAt (by simp)).hasFDerivAt.comp 0 hA'
  rw [ContinuousLinearMap.comp_zero] at hR'
  have hD' : HasFDerivAt (𝕜 := ℝ) (fun x => E (R (A x))) 0 0 := by
    have h := E.hasFDerivAt.comp 0 hR'
    rw [ContinuousLinearMap.comp_zero] at h
    exact h
  refine ⟨?_, hD, hD'⟩
  change (A 0).inverse e = e
  rw [hA0]
  change ((ContinuousLinearEquiv.refl ℝ Y).toContinuousLinearMap).inverse e = e
  rw [ContinuousLinearMap.inverse_equiv]
  rfl

/-- The scalar slot is stationary, and each of the other three slots has
derivative given by the original coordinate projection. -/
private theorem increment_at_zero (P : Y →L[ℝ] Y →L[ℝ] Y) (e : Y)
    (hleft : ∀ y, P e y = y) (D : (Fin 3 → Y) → Y) (hD0 : D 0 = e)
    (hD : ContDiffAt ℝ 1 D 0) (hD' : HasFDerivAt (𝕜 := ℝ) D 0 0) :
    let g := fun x =>
      Fin.cases (motive := fun _ : Fin 4 => Y) ((2 : ℝ) • D x - e)
        (fun i => P (D x) (x i))
    g 0 = Fin.cases (motive := fun _ : Fin 4 => Y) e (fun _ => 0) ∧
    ContDiffAt ℝ 1 g 0 ∧
    (∀ x, fderiv ℝ g 0 x = Fin.cases (motive := fun _ : Fin 4 => Y) 0 x) := by
  let g := fun (x : Fin 3 → Y) =>
    Fin.cases (motive := fun _ : Fin 4 => Y) ((2 : ℝ) • D x - e)
      (fun i => P (D x) (x i))
  let p : Fin 3 → (Fin 3 → Y) →L[ℝ] Y := fun i => ContinuousLinearMap.proj i
  let c : Fin 4 → (Fin 3 → Y) →L[ℝ] Y :=
    Fin.cases (motive := fun _ : Fin 4 => (Fin 3 → Y) →L[ℝ] Y) 0 p
  have hcd : ContDiffAt ℝ 1 g 0 := by
    apply contDiffAt_pi.2
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · change ContDiffAt ℝ 1 (fun x => (2 : ℝ) • D x - e) 0
      exact (hD.const_smul _).sub contDiffAt_const
    · change ContDiffAt ℝ 1 (fun x => P (D x) (p i x)) 0
      exact (P.contDiff.contDiffAt.comp 0 hD).clm_apply (p i).contDiff.contDiffAt
  have hfd : HasFDerivAt g (ContinuousLinearMap.pi c) 0 := by
    apply hasFDerivAt_pi.2
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · change HasFDerivAt (𝕜 := ℝ) (fun x => (2 : ℝ) • D x - e) 0 0
      have h := (hD'.const_smul (2 : ℝ)).sub (hasFDerivAt_const e (0 : Fin 3 → Y))
      rw [smul_zero, sub_zero] at h
      exact h
    · change HasFDerivAt (𝕜 := ℝ) (fun x => P (D x) (p i x)) (p i) 0
      have hPD : HasFDerivAt (𝕜 := ℝ) (fun x => P (D x)) 0 0 := by
        have h := P.hasFDerivAt.comp 0 hD'
        rw [ContinuousLinearMap.comp_zero] at h
        exact h
      have h := hPD.clm_apply (p i).hasFDerivAt
      have hc : (P (D 0)).comp (p i) + (0 : (Fin 3 → Y) →L[ℝ] Y →L[ℝ] Y).flip (p i 0)
          = p i := by
        ext x
        simp [hD0, hleft]
      rw [hc] at h
      exact h
  refine ⟨?_, hcd, ?_⟩
  · funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · change (2 : ℝ) • D 0 - e = e
      rw [hD0, two_smul, add_sub_cancel_right]
    · change P (D 0) ((0 : Fin 3 → Y) i) = 0
      simp
  · intro x
    rw [hfd.fderiv]
    funext j
    exact Fin.cases (by rfl) (fun i => by rfl) j

end

theorem the_local_cayley_denominator_lies_in_the_closed_product_and_gives_the_exact_increment_differential :
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    ∀ (S : Submodule ℝ Y) (e : Y) (P : Y →L[ℝ] Y →L[ℝ] Y),
      IsClosed (S : Set Y) → e ∈ S → (∀ y, P e y = y) →
      (∀ x ∈ S, ∀ y ∈ S, P x y ∈ S) →
      let t := fun (x : Fin 3 → Y) => (1 / 4 : ℝ) • ∑ i, P (x i) (x i)
      let D := fun (x : Fin 3 → Y) =>
        ((ContinuousLinearMap.id ℝ Y) + P (t x)).inverse e
      let g := fun (x : Fin 3 → Y) =>
        Fin.cases (motive := fun _ : Fin 4 => Y) ((2 : ℝ) • D x - e)
          (fun i => P (D x) (x i))
      D 0 = e ∧ ContDiffAt ℝ 1 D 0 ∧ fderiv ℝ D 0 = 0 ∧
      g 0 = Fin.cases (motive := fun _ : Fin 4 => Y) e (fun _ => 0) ∧
      ContDiffAt ℝ 1 g 0 ∧
      (∀ x, fderiv ℝ g 0 x = Fin.cases (motive := fun _ : Fin 4 => Y) 0 x) ∧
      ∀ᶠ x in 𝓝 (0 : Fin 3 → Y),
        ((ContinuousLinearMap.id ℝ Y) + P (t x)).IsInvertible ∧
        D x + P (t x) (D x) = e ∧
        ((∀ i, x i ∈ S) → D x ∈ S ∧ (∀ j, g x j ∈ S)) := by
  intro Y _ _ _ S e P hS he hleft hprod
  dsimp only
  let t := fun (x : Fin 3 → Y) => (1 / 4 : ℝ) • ∑ i, P (x i) (x i)
  let A := fun x => ContinuousLinearMap.id ℝ Y + P (t x)
  let D := fun x => (A x).inverse e
  let g := fun x => Fin.cases (motive := fun _ : Fin 4 => Y)
    ((2 : ℝ) • D x - e) (fun i => P (D x) (x i))
  obtain ⟨ht0, ht, ht'⟩ := quadratic_at_zero P
  obtain ⟨hD0, hD, hD'⟩ := denominator_at_zero P e t ht0 ht ht'
  obtain ⟨hg0, hg, hg'⟩ := increment_at_zero P e hleft D hD0 hD hD'
  refine ⟨hD0, hD, hD'.fderiv, hg0, hg, hg', ?_⟩
  have hnorm : ContinuousAt (fun x => ‖P (t x)‖) 0 :=
    ((P.continuous.comp ht.continuous).norm).continuousAt
  have hsmall : ∀ᶠ x in 𝓝 (0 : Fin 3 → Y), ‖P (t x)‖ < 1 / 2 :=
    hnorm.eventually_lt continuousAt_const (by norm_num [t])
  filter_upwards [hsmall] with x hx
  have hx' : ‖P (t x)‖ < 1 := hx.trans (by norm_num)
  have hA : (A x).IsInvertible := invertible_add_small (P (t x)) hx'
  have hAx : (A x) (D x) = e := (hA.inverse_apply_eq.mp rfl).symm
  refine ⟨hA, hAx, ?_⟩
  intro hxs
  have hts : t x ∈ S :=
    S.smul_mem _ (Submodule.sum_mem S fun i _ => hprod (x i) (hxs i) (x i) (hxs i))
  have hDs : D x ∈ S :=
    inverse_in_closed_submodule S hS e he (P (t x)) hx' (hprod _ hts) hA
  refine ⟨hDs, ?_⟩
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · change (2 : ℝ) • D x - e ∈ S
    exact S.sub_mem (S.smul_mem _ hDs) he
  · change P (D x) (x i) ∈ S
    exact hprod _ hDs _ (hxs i)

end KnotHolonomy.ProofExecution20261113.TheLocalCayleyGaugeHasAnActualInverseInTheClosedScalarGraphAndIdentityLinearPart

