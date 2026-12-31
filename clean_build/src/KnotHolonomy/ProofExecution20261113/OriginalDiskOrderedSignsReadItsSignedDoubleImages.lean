import KnotHolonomy.Geometry.ImmersedDiskFiniteness
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalDerivativeComparison
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalLinearMaps

noncomputable section
open Set Function Filter Topology ContinuousMap
open KnotHolonomy.Dots.SharedGeometry
open DifferentialGeometry.Topology
open scoped Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskOrderedSignsReadItsSignedDoubleImages

private abbrev Pair := E2 × E2
private abbrev b₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
private abbrev b₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

private def orderedProductChart : E4 ≃L[ℝ] Pair :=
  (b₄.equiv (b₂.prod b₂) (finSumFinEquiv (m := 2) (n := 2)).symm).toContinuousLinearEquiv

private theorem orderedProductChart_basis (j : Fin 4) :
    orderedProductChart (EuclideanSpace.single j 1) =
      (![(basis2 0,0), (basis2 1,0), (0,basis2 0), (0,basis2 1)] : Fin 4 → Pair) j := by
  rw [← EuclideanSpace.basisFun_apply]
  change b₄.equiv (b₂.prod b₂) (finSumFinEquiv (m := 2) (n := 2)).symm (b₄ j) = _
  rw [Module.Basis.equiv_apply, Module.Basis.prod_apply]
  have h (k : Fin 4) : (finSumFinEquiv (m := 2) (n := 2)).symm k =
      (![Sum.inl (0 : Fin 2), Sum.inl 1, Sum.inr 0, Sum.inr 1] : Fin 4 → Fin 2 ⊕ Fin 2) k := by
    fin_cases k <;> rfl
  rw [h]
  fin_cases j <;> simp [basis2, EuclideanSpace.basisFun_apply]

private theorem orderedProductChart_det (D : Pair →L[ℝ] E4) :
    LinearMap.det (D.comp (orderedProductChart : E4 →L[ℝ] Pair)).toLinearMap =
      Matrix.det (fun i j =>
        (![D (basis2 0,0), D (basis2 1,0), D (0,basis2 0), D (0,basis2 1)] : Fin 4 → E4) j i) := by
  rw [← LinearMap.det_toMatrix b₄]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  change b₄.repr (D (orderedProductChart (b₄ j))) i = _
  rw [show b₄ j = EuclideanSpace.single j 1 from EuclideanSpace.basisFun_apply (Fin 4) ℝ j,
    orderedProductChart_basis]
  have he (v : E4) : b₄.repr v i = v i := rfl
  rw [he]
  fin_cases j <;> rfl

private theorem degree_linear_map_on_ball (A : E4 ≃L[ℝ] E4) (r : ℝ) (hr : 0 < r) :
    let B := Metric.ball (0 : E4) r
    let V : Set B := {(⟨0, Metric.mem_ball_self hr⟩ : B)}ᶜ
    ∀ h : C(B,E4), (∀ y : B, h y = A (y : E4)) →
      ∀ hh : MapsTo h V ({0}ᶜ : Set E4),
      (integralRelativeHomologyMap 4 h hh) =
        (SignType.sign (LinearMap.det A.toLinearMap) : ℤ) •
          integralRelativeHomologyMap 4 (singularSubspaceInclusion B)
            (neighborhoodPointComplement_mapsTo (0 : E4) B (Metric.mem_ball_self hr)) := by
  dsimp only
  intro h hhval hh
  let B := Metric.ball (0 : E4) r
  let j : C(B,E4) := singularSubspaceInclusion B
  let A' : C(E4,E4) := toContinuousMap A
  have hAj : h = A'.comp j := ContinuousMap.ext hhval
  subst h
  let hj := neighborhoodPointComplement_mapsTo (0 : E4) B (Metric.mem_ball_self hr)
  have hA : MapsTo A' ({0}ᶜ : Set E4) ({0}ᶜ : Set E4) :=
    fun _ hx hz => hx (A.injective (hz.trans (map_zero A).symm))
  have hdim : Module.finrank ℝ E4 = 4 := by
    simp [E4, KnotHolonomy.Unknotting.SphereChart.E4]
  have hsign (n : ℕ) (hn : Module.finrank ℝ E4 = n) :
      integralRelativeHomologyMap n A' hA =
        (SignType.sign (LinearMap.det A.toLinearMap) : ℤ) • LinearMap.id := by
    subst n
    exact integralRelativeHomologyMap_linearEquiv_eq_det_sign A
  change integralRelativeHomologyMap 4 (A'.comp j) (hA.comp hj) =
    _ • integralRelativeHomologyMap 4 j hj
  rw [integralRelativeHomologyMap_comp 4 j A' hj hA, hsign 4 hdim]
  ext x
  rfl

/-- At an actual regular zero of the difference of the two physical fillings,
the degree-four relative map in the ordered positive two-disk product chart
acts by exactly the sign of the actual four-column derivative matrix. The
relatively calibrated source is a genuine whole chart ball inside both disks;
the negative derivative of the second sheet is included in the matrix. -/
theorem the_actual_disk_difference_local_h4_has_its_ordered_determinant_sign
    (f g : E2 → E4) (a : E2 × E2)
    (hf : ContDiffAt ℝ ∞ f a.1) (hg : ContDiffAt ℝ ∞ g a.2)
    (ha₁ : a.1 ∈ interiorD2) (ha₂ : a.2 ∈ interiorD2) (hzero : f a.1 = g a.2) :
    let D := fderiv ℝ (fun y : E2 × E2 => f y.1 - g y.2) a
    let δ := Matrix.det (fun i j =>
        (![D (basis2 0,0), D (basis2 1,0), D (0,basis2 0), D (0,basis2 1)] : Fin 4 → E4) j i)
    δ ≠ 0 →
    ∃ e : E4 ≃L[ℝ] (E2 × E2),
      (∀ j : Fin 4, e (EuclideanSpace.single j 1) =
        (![(basis2 0,0), (basis2 1,0), (0,basis2 0), (0,basis2 1)] : Fin 4 → E2 × E2) j) ∧
      ∃ (r : ℝ) (hr : 0 < r),
        let B := Metric.ball (0 : E4) r
        let V : Set B := {(⟨0, Metric.mem_ball_self hr⟩ : B)}ᶜ
        (∀ v ∈ B, (a + e v).1 ∈ interiorD2 ∧ (a + e v).2 ∈ interiorD2) ∧
        ∃ h : C(B,E4), (∀ v : B, h v = f (a + e (v : E4)).1 - g (a + e (v : E4)).2) ∧
          ∃ hh : MapsTo h V ({0}ᶜ : Set E4),
            integralRelativeHomologyMap 4 h hh =
              (SignType.sign δ : ℤ) • integralRelativeHomologyMap 4
                (singularSubspaceInclusion B)
                (neighborhoodPointComplement_mapsTo (0 : E4) B (Metric.mem_ball_self hr)) := by
  dsimp only
  intro hδ
  let F : Pair → E4 := fun y => f y.1 - g y.2
  let D := fderiv ℝ F a
  let e := orderedProductChart
  let L := D.comp (e : E4 →L[ℝ] Pair)
  let δ := Matrix.det (fun i j =>
    (![D (basis2 0,0), D (basis2 1,0), D (0,basis2 0), D (0,basis2 1)] : Fin 4 → E4) j i)
  have hdet : LinearMap.det L.toLinearMap = δ := orderedProductChart_det D
  have hLin : Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot]
    by_contra h
    exact (hdet.trans_ne hδ) (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  have hdim : Module.finrank ℝ E4 = Module.finrank ℝ E4 := rfl
  have hL : Bijective L.toLinearMap :=
    ⟨hLin, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hLin⟩
  let A : E4 ≃L[ℝ] E4 := (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv
  let X : E4 → Pair := fun v => a + e v
  have hX0 : X 0 = a := by simp [X]
  have hX : HasFDerivAt X (e : E4 →L[ℝ] Pair) 0 :=
    (e : E4 →L[ℝ] Pair).hasFDerivAt.const_add a
  have hCd : ContDiffAt ℝ ∞ F a :=
    (hf.comp a contDiffAt_fst).sub (hg.comp a contDiffAt_snd)
  have hF : HasFDerivAt F D (X 0) := by
    rw [hX0]
    exact (hCd.differentiableAt (by simp)).hasFDerivAt
  have hD : HasFDerivAt (F ∘ X) (A : E4 →L[ℝ] E4) 0 := hF.comp 0 hX
  have hF0 : (F ∘ X) 0 = 0 := by simp [F, hX0, hzero]
  have hcX : Continuous X := continuous_const.add e.continuous
  let Y : Set E4 := { v | (X v).1 ∈ interiorD2 ∧ (X v).2 ∈ interiorD2 }
  have hY : IsOpen Y :=
    (Metric.isOpen_ball.preimage (continuous_fst.comp hcX)).inter
      (Metric.isOpen_ball.preimage (continuous_snd.comp hcX))
  have hY0 : (0 : E4) ∈ Y := by simpa [Y, hX0] using And.intro ha₁ ha₂
  have hCD0 : ContDiffAt ℝ ∞ (F ∘ X) 0 := by
    apply ContDiffAt.comp (g := F) (f := X) 0
    · rw [hX0]
      exact hCd
    · exact (contDiffAt_const.add (e : E4 →L[ℝ] Pair).contDiff.contDiffAt)
  obtain ⟨s, hs, hsc⟩ := contDiffAt_zero.mp (hCD0.of_le (by simp : 0 ≤ ∞))
  obtain ⟨r, hr, hrs, u, h, hu, hh, hup, hhp, hcomp⟩ :=
    exists_ball_relative_homologyMap_eq_derivative A hF0 hD
      (Filter.inter_mem hs (hY.mem_nhds hY0)) (hsc.mono inter_subset_left)
  refine ⟨e, orderedProductChart_basis, r, hr, fun v hv => (hrs hv).2, h, hh, hhp, ?_⟩
  change integralRelativeHomologyMap 4 h hhp =
    (SignType.sign δ : ℤ) • integralRelativeHomologyMap 4
      (singularSubspaceInclusion (Metric.ball (0 : E4) r))
      (neighborhoodPointComplement_mapsTo (0 : E4) _ (Metric.mem_ball_self hr))
  refine (hcomp 3).trans ?_
  have heq := degree_linear_map_on_ball A r hr u hu hup
  simpa only [show LinearMap.det A.toLinearMap = δ from hdet] using heq

end KnotHolonomy.ProofExecution20261113.OriginalDiskOrderedSignsReadItsSignedDoubleImages

