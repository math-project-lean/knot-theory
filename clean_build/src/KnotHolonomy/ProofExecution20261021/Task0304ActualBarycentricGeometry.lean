import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-!
Genuine barycentric geometry on the EXACT real standard simplex at the pinned
`SimplexCategory.toTop₀`, hence at `TopCat.toSSetObjEquiv`.

The current pin uses `Convexity.StdSimplex`, with finitely supported nonnegative
weights of total mass one; it does not use the deprecated `stdSimplex` subtype.
`SimplexCategory.toTop` adds the standard universe lift, and `barycentricTopMap`
uses precisely that functor's lift of the continuous selfmap constructed here.

For each permutation σ, vertex k is the uniform probability distribution on
σ {0,...,k}. The resulting affine selfmap has the actual coordinates requested
by geometric barycentric subdivision. The mesh estimate below is PROVED from
pairwise bounds on the original vertices, through finite convex combinations
and the triangle inequality. In particular no shrinking or smallness premise
is hidden in the definition of a subdivision cell.

Verification status and exact source/artifact pins are recorded separately in
the strict runner receipts. This is geometry only: no subdivision chain map,
signs, chain homotopy, open-cover small-chain comparison, excision, Thom class
or global meridian functional is asserted.
-/

noncomputable section
open CategoryTheory Convexity
open scoped Simplicial
set_option autoImplicit false

universe u v

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricGeometry

/-- The literal unlifted domain in `SimplexCategory.toTop₀.obj ⦋n⦌`. -/
abbrev ActualSimplex (n : ℕ) := StdSimplex ℝ (Fin (n + 1))

/-- The first k+1 vertices in the order given by σ. -/
def prefixSet {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    Finset (Fin (n + 1)) :=
  (Finset.Iic k).image σ

@[simp]
theorem mem_prefixSet {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (k j : Fin (n + 1)) : j ∈ prefixSet σ k ↔ σ.symm j ≤ k := by
  constructor
  · intro hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    simpa using hi
  · intro hj
    exact Finset.mem_image.mpr
      ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩

@[simp]
theorem prefixSet_card {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) : (prefixSet σ k).card = k.val + 1 := by
  rw [prefixSet, Finset.card_image_of_injective _ σ.injective, Fin.card_Iic]

theorem prefixSet_nonempty {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) : (prefixSet σ k).Nonempty := by
  exact ⟨σ k, by simp⟩

theorem prefixSet_mono {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    {k l : Fin (n + 1)} (hkl : k ≤ l) : prefixSet σ k ⊆ prefixSet σ l := by
  intro j hj
  exact (mem_prefixSet σ l j).2 (((mem_prefixSet σ k j).1 hj).trans hkl)

/-- The actual k-th barycentric vertex, as an element of the exact simplex. -/
def prefixBarycenter {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) : ActualSimplex n :=
  StdSimplex.subBarycenter (prefixSet σ k) (prefixSet_nonempty σ k)

private theorem subBarycenter_weight {I : Type*} [DecidableEq I] (s : Finset I) (hs : s.Nonempty)
    (j : I) : (StdSimplex.subBarycenter (K := ℝ) s hs).weights j =
      if j ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  classical
  simp [StdSimplex.weights_subBarycenter, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.single_apply, eq_comm]

/-- Explicit coordinates: the coefficient is exactly 1/(k+1) on the prefix. -/
theorem prefixBarycenter_weights {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (k j : Fin (n + 1)) :
    (prefixBarycenter σ k).weights j =
      if σ.symm j ≤ k then (1 : ℝ) / (k.val + 1) else 0 := by
  rw [prefixBarycenter, subBarycenter_weight]
  simp [div_eq_mul_inv]

/-- Every flag ends at the actual barycentre of the entire standard simplex. -/
theorem prefixBarycenter_last {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    prefixBarycenter σ (Fin.last n) =
      (StdSimplex.barycenter : ActualSimplex n) := by
  apply StdSimplex.ext
  ext j
  rw [prefixBarycenter_weights, StdSimplex.weights_barycenter_apply]
  have hle : σ.symm j ≤ Fin.last n := Fin.le_last _
  simp [hle]

/-- The genuine affine barycentric cell associated to σ. -/
def barycentricAffine {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    ConvexSpace.AffineMap ℝ (ActualSimplex n) (ActualSimplex n) :=
  StdSimplex.affineMapMk (prefixBarycenter σ)

@[simp]
theorem barycentricAffine_single {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) :
    barycentricAffine σ (StdSimplex.single k) = prefixBarycenter σ k := by
  simp [barycentricAffine]

/-- Dimension zero is the identity on the literal singleton simplex. -/
@[simp]
theorem barycentricAffine_zero (σ : Equiv.Perm (Fin 1)) :
    barycentricAffine σ = ConvexSpace.AffineMap.id (ActualSimplex 0) := by
  apply StdSimplex.affineMap_ext
  intro k
  simp only [barycentricAffine_single, ConvexSpace.AffineMap.id_apply]
  apply StdSimplex.ext
  ext j
  have hk : k = 0 := Fin.eq_zero k
  have hj : j = 0 := Fin.eq_zero j
  subst k
  subst j
  simp

/-- Coordinates of every point in the affine cell, not only of its vertices. -/
theorem barycentricAffine_weights {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (x : ActualSimplex n) (j : Fin (n + 1)) :
    (barycentricAffine σ x).weights j =
      ∑ k, x.weights k * (prefixBarycenter σ k).weights j := by
  rw [barycentricAffine, StdSimplex.affineMapMk_apply, StdSimplex.weights_iConvexComb]
  simp [Finsupp.sum_fintype]

/-- Membership is literal: the map returns nonnegative coordinates of total 1. -/
theorem barycentricAffine_simplex_membership {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (x : ActualSimplex n) :
    (∀ j, 0 ≤ (barycentricAffine σ x).weights j) ∧
      ∑ j, (barycentricAffine σ x).weights j = 1 := by
  exact ⟨fun j => (barycentricAffine σ x).weights_nonneg j,
    (barycentricAffine σ x).total_of_fintype⟩

/-- Continuity in the SAME topology used by the pinned singular functor. -/
theorem continuous_barycentricAffine {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) : Continuous (barycentricAffine σ) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff]
  apply continuous_pi
  intro j
  simp_rw [Function.comp_apply, barycentricAffine_weights]
  fun_prop

/-- Bundled continuous selfmap on the exact unlifted singular domain. -/
def barycentricContinuousMap {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    C(ActualSimplex n, ActualSimplex n) :=
  ⟨barycentricAffine σ, continuous_barycentricAffine σ⟩

/-- The SAME map on `SimplexCategory.toTop`, using its actual ULift functor. -/
def barycentricTopMap {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ SimplexCategory.toTop.{u}.obj ⦋n⦌ :=
  TopCat.uliftFunctor.map (TopCat.ofHom (barycentricContinuousMap σ))

/-- Exact degree-zero identity also on the lifted topological simplex. -/
@[simp]
theorem barycentricTopMap_zero (σ : Equiv.Perm (Fin 1)) :
    barycentricTopMap.{u} σ = 𝟙 (SimplexCategory.toTop.{u}.obj ⦋0⦌) := by
  ext x
  exact Subsingleton.elim _ _

/-- The lift changes only the universe, and commutes with the actual map. -/
theorem barycentricTopMap_apply {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (x : ActualSimplex n) :
    barycentricTopMap.{u} σ
        ((SimplexCategory.toTop₀.obj ⦋n⦌).uliftFunctorObjHomeo x) =
      (SimplexCategory.toTop₀.obj ⦋n⦌).uliftFunctorObjHomeo (barycentricAffine σ x) := rfl

/-- The standard geometric mesh ratio, including the degenerate n=0 case. -/
def meshRatio (n : ℕ) : ℝ := (n : ℝ) / ((n + 1 : ℕ) : ℝ)

theorem meshRatio_nonneg (n : ℕ) : 0 ≤ meshRatio n := by
  unfold meshRatio
  positivity

theorem meshRatio_lt_one (n : ℕ) : meshRatio n < 1 := by
  unfold meshRatio
  apply (div_lt_one (by positivity : 0 < ((n + 1 : ℕ) : ℝ))).2
  exact_mod_cast Nat.lt_succ_self n

section NormedGeometry

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] ConvexSpace.ofModule

/-- An actual affine simplex with arbitrary vertices in a real normed space. -/
def affineSimplex {n : ℕ} (vtx : Fin (n + 1) → E) :
    ConvexSpace.AffineMap ℝ (ActualSimplex n) E :=
  StdSimplex.affineMapMk vtx

@[simp]
theorem affineSimplex_single {n : ℕ} (vtx : Fin (n + 1) → E)
    (i : Fin (n + 1)) : affineSimplex vtx (StdSimplex.single i) = vtx i := by
  simp [affineSimplex]

theorem affineSimplex_apply {n : ℕ} (vtx : Fin (n + 1) → E)
    (x : ActualSimplex n) : affineSimplex vtx x = ∑ i, x.weights i • vtx i :=
  StdSimplex.affineMapMk_apply_eq_sum_of_fintype vtx x

theorem continuous_affineSimplex {n : ℕ} (vtx : Fin (n + 1) → E) :
    Continuous (affineSimplex vtx) := StdSimplex.continuous_of_affineMap _

private def finiteBarycenter {I : Type*} (s : Finset I) (vtx : I → E) : E :=
  ∑ i ∈ s, (s.card : ℝ)⁻¹ • vtx i

private theorem uniform_total {I : Type*} (s : Finset I) (hs : s.Nonempty) :
    ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]

private theorem finiteBarycenter_scale_card {I : Type*}
    (s : Finset I) (hs : s.Nonempty) (vtx : I → E) :
    (s.card : ℝ) • finiteBarycenter s vtx = ∑ i ∈ s, vtx i := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  rw [finiteBarycenter, ← Finset.smul_sum, smul_smul, mul_inv_cancel₀ hc, one_smul]

private theorem finiteBarycenter_sub {I : Type*} (s : Finset I)
    (hs : s.Nonempty) (vtx : I → E) (z : E) :
    finiteBarycenter s vtx - z = ∑ i ∈ s, (s.card : ℝ)⁻¹ • (vtx i - z) := by
  calc
    finiteBarycenter s vtx - z =
        (∑ i ∈ s, (s.card : ℝ)⁻¹ • vtx i) -
          (∑ i ∈ s, (s.card : ℝ)⁻¹) • z := by
      simp only [uniform_total s hs, one_smul, finiteBarycenter]
    _ = ∑ i ∈ s, (s.card : ℝ)⁻¹ • (vtx i - z) := by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      simp_rw [smul_sub]

private theorem finiteBarycenter_sub_norm_le {I : Type*} (s : Finset I)
    (hs : s.Nonempty) (vtx : I → E) (z : E) (D : ℝ)
    (hv : ∀ i ∈ s, ‖vtx i - z‖ ≤ D) : ‖finiteBarycenter s vtx - z‖ ≤ D := by
  rw [finiteBarycenter_sub s hs vtx z]
  exact norm_sum_smul_le (fun _ _ => by positivity) (uniform_total s hs) hv

private theorem affineSimplex_subBarycenter {n : ℕ} (vtx : Fin (n + 1) → E)
    (s : Finset (Fin (n + 1))) (hs : s.Nonempty) :
    affineSimplex vtx (StdSimplex.subBarycenter (K := ℝ) s hs) =
      finiteBarycenter s vtx := by
  rw [affineSimplex, StdSimplex.affineMapMk_apply, iConvexComb_eq_sum,
    StdSimplex.weights_subBarycenter,
    ← Finsupp.sum_finsetSum_index (by simp) (by simp [add_smul])]
  simp [finiteBarycenter]

/-- The vertices of the actual affine cell in the given ambient normed space. -/
def subdivideVertices {n : ℕ} (vtx : Fin (n + 1) → E)
    (σ : Equiv.Perm (Fin (n + 1))) : Fin (n + 1) → E :=
  fun k => affineSimplex vtx (prefixBarycenter σ k)

/-- These are the literal averages v(σ0),...,v(σk). -/
theorem subdivideVertices_eq_average {n : ℕ} (vtx : Fin (n + 1) → E)
    (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    subdivideVertices vtx σ k =
      ((k.val + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.Iic k, vtx (σ i) := by
  rw [subdivideVertices, prefixBarycenter, affineSimplex_subBarycenter,
    finiteBarycenter, ← Finset.smul_sum, prefixSet_card]
  congr 1
  exact Finset.sum_image (fun a _ b _ hab => σ.injective hab)

/-- Restriction to a barycentric cell is the affine simplex on its new vertices. -/
theorem affineSimplex_comp_barycentric {n : ℕ} (vtx : Fin (n + 1) → E)
    (σ : Equiv.Perm (Fin (n + 1))) :
    (affineSimplex vtx).comp (barycentricAffine σ) =
      affineSimplex (subdivideVertices vtx σ) := by
  apply StdSimplex.affineMap_ext
  intro k
  simp [subdivideVertices]

/-- Exact finite-set identity responsible for barycentric shrinking. -/
private theorem finiteBarycenter_nested_difference {I : Type*} [DecidableEq I]
    (s t : Finset I) (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ⊆ t)
    (vtx : I → E) :
    finiteBarycenter s vtx - finiteBarycenter t vtx =
      (t.card : ℝ)⁻¹ • ∑ j ∈ t \ s, (finiteBarycenter s vtx - vtx j) := by
  have hc : ((t \ s).card : ℝ) + (s.card : ℝ) = (t.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hst
  have hsum : (∑ j ∈ t \ s, (finiteBarycenter s vtx - vtx j)) =
      (t.card : ℝ) • (finiteBarycenter s vtx - finiteBarycenter t vtx) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      Finset.sum_sdiff_eq_sub hst, ← finiteBarycenter_scale_card s hs vtx,
      ← finiteBarycenter_scale_card t ht vtx]
    calc
      ((t \ s).card : ℝ) • finiteBarycenter s vtx -
          ((t.card : ℝ) • finiteBarycenter t vtx -
            (s.card : ℝ) • finiteBarycenter s vtx) =
          (((t \ s).card : ℝ) + (s.card : ℝ)) • finiteBarycenter s vtx -
            (t.card : ℝ) • finiteBarycenter t vtx := by module
      _ = (t.card : ℝ) • (finiteBarycenter s vtx - finiteBarycenter t vtx) := by
        rw [hc, smul_sub]
  have ht0 : (t.card : ℝ) ≠ 0 := by exact_mod_cast ht.card_ne_zero
  rw [hsum, smul_smul, inv_mul_cancel₀ ht0, one_smul]

/-- The norm estimate for nested NONEMPTY finite vertex sets is proved here. -/
private theorem finiteBarycenter_nested_dist_le {I : Type*} [DecidableEq I]
    (s t : Finset I) (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ⊆ t)
    (vtx : I → E) (D : ℝ) (n : ℕ) (htcard : t.card ≤ n + 1)
    (hv : ∀ i ∈ t, ∀ j ∈ t, dist (vtx i) (vtx j) ≤ D) :
    dist (finiteBarycenter s vtx) (finiteBarycenter t vtx) ≤ meshRatio n * D := by
  obtain ⟨i₀, hi₀⟩ := hs
  have hs₀ : s.Nonempty := ⟨i₀, hi₀⟩
  have hD : 0 ≤ D := by simpa using hv i₀ (hst hi₀) i₀ (hst hi₀)
  have hnorm : ∀ j ∈ t \ s, ‖finiteBarycenter s vtx - vtx j‖ ≤ D := by
    intro j hj
    apply finiteBarycenter_sub_norm_le s ⟨i₀, hi₀⟩ vtx (vtx j) D
    intro i hi
    simpa only [← dist_eq_norm] using hv i (hst hi) j (Finset.mem_sdiff.mp hj).1
  have hbpos : 0 < (t.card : ℝ) := by exact_mod_cast ht.card_pos
  have hNpos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have ha : (1 : ℝ) ≤ (s.card : ℝ) := by
    exact_mod_cast (show 1 ≤ s.card from Nat.succ_le_iff.mpr hs₀.card_pos)
  have hb : (t.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast htcard
  have hc : ((t \ s).card : ℝ) + (s.card : ℝ) = (t.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hst
  have hratio : ((t \ s).card : ℝ) / (t.card : ℝ) ≤ meshRatio n := by
    unfold meshRatio
    apply (div_le_div_iff₀ hbpos hNpos).2
    have hamul : ((n + 1 : ℕ) : ℝ) ≤
        (s.card : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right ha hNpos.le
    have hcmul := congrArg (fun z : ℝ => z * ((n + 1 : ℕ) : ℝ)) hc
    simp only [add_mul] at hcmul
    have hN : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by simp
    calc
      ((t \ s).card : ℝ) * ((n + 1 : ℕ) : ℝ) =
          (t.card : ℝ) * ((n + 1 : ℕ) : ℝ) -
            (s.card : ℝ) * ((n + 1 : ℕ) : ℝ) := by nlinarith only [hcmul]
      _ ≤ (t.card : ℝ) * ((n + 1 : ℕ) : ℝ) - (t.card : ℝ) :=
        sub_le_sub_left (hb.trans hamul) _
      _ = (n : ℝ) * (t.card : ℝ) := by rw [hN]; ring
  rw [dist_eq_norm,
    finiteBarycenter_nested_difference s t ⟨i₀, hi₀⟩ ht hst vtx,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbpos.le)]
  calc
    (t.card : ℝ)⁻¹ * ‖∑ j ∈ t \ s, (finiteBarycenter s vtx - vtx j)‖ ≤
        (t.card : ℝ)⁻¹ * ∑ j ∈ t \ s, ‖finiteBarycenter s vtx - vtx j‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hbpos.le)
    _ ≤ (t.card : ℝ)⁻¹ * ∑ _j ∈ t \ s, D :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hnorm) (inv_nonneg.mpr hbpos.le)
    _ = (((t \ s).card : ℝ) / (t.card : ℝ)) * D := by
      simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      ring
    _ ≤ meshRatio n * D := mul_le_mul_of_nonneg_right hratio hD

/-- ANY pair of nested-prefix barycentres has the genuine n/(n+1) bound. -/
theorem subdivideVertices_dist_le {n : ℕ} (vtx : Fin (n + 1) → E)
    (D : ℝ) (hv : ∀ i j, dist (vtx i) (vtx j) ≤ D)
    (σ : Equiv.Perm (Fin (n + 1))) (k l : Fin (n + 1)) :
    dist (subdivideVertices vtx σ k) (subdivideVertices vtx σ l) ≤ meshRatio n * D := by
  have hordered : ∀ a b : Fin (n + 1), a ≤ b →
      dist (subdivideVertices vtx σ a) (subdivideVertices vtx σ b) ≤ meshRatio n * D := by
    intro a b hab
    rw [subdivideVertices, subdivideVertices, prefixBarycenter, prefixBarycenter,
      affineSimplex_subBarycenter, affineSimplex_subBarycenter]
    apply finiteBarycenter_nested_dist_le
      (prefixSet σ a) (prefixSet σ b) (prefixSet_nonempty σ a)
      (prefixSet_nonempty σ b) (prefixSet_mono σ hab) vtx D n
    · simpa using Nat.succ_le_of_lt b.isLt
    · intro i _ j _
      exact hv i j
  rcases le_total k l with hkl | hlk
  · exact hordered k l hkl
  · simpa only [dist_comm] using hordered l k hlk

private theorem affineSimplex_sub_point {n : ℕ} (vtx : Fin (n + 1) → E)
    (x : ActualSimplex n) (z : E) :
    affineSimplex vtx x - z = ∑ i, x.weights i • (vtx i - z) := by
  calc
    affineSimplex vtx x - z =
        (∑ i, x.weights i • vtx i) - (∑ i, x.weights i) • z := by
      rw [x.total_of_fintype, one_smul, affineSimplex_apply]
    _ = ∑ i, x.weights i • (vtx i - z) := by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      simp_rw [smul_sub]

private theorem affineSimplex_dist_point_le {n : ℕ} (vtx : Fin (n + 1) → E)
    (x : ActualSimplex n) (z : E) (D : ℝ)
    (hv : ∀ i, dist (vtx i) z ≤ D) : dist (affineSimplex vtx x) z ≤ D := by
  rw [dist_eq_norm, affineSimplex_sub_point]
  apply norm_sum_smul_le (fun i _ => x.weights_nonneg i) x.total_of_fintype
  intro i _
  simpa only [dist_eq_norm] using hv i

/-- A pairwise vertex bound controls the entire affine simplex image. -/
theorem affineSimplex_dist_le {n : ℕ} (vtx : Fin (n + 1) → E) (D : ℝ)
    (hv : ∀ i j, dist (vtx i) (vtx j) ≤ D) (x y : ActualSimplex n) :
    dist (affineSimplex vtx x) (affineSimplex vtx y) ≤ D := by
  apply affineSimplex_dist_point_le vtx x (affineSimplex vtx y) D
  intro i
  rw [dist_comm]
  apply affineSimplex_dist_point_le vtx y (vtx i) D
  intro j
  exact hv j i

/-- The whole geometric barycentric cell, with no vertex-only restriction. -/
theorem barycentricCell_dist_le {n : ℕ} (vtx : Fin (n + 1) → E) (D : ℝ)
    (hv : ∀ i j, dist (vtx i) (vtx j) ≤ D)
    (σ : Equiv.Perm (Fin (n + 1))) (x y : ActualSimplex n) :
    dist (affineSimplex vtx (barycentricAffine σ x))
      (affineSimplex vtx (barycentricAffine σ y)) ≤ meshRatio n * D := by
  have hcomp := affineSimplex_comp_barycentric vtx σ
  have hx := congrArg (fun f : ConvexSpace.AffineMap ℝ (ActualSimplex n) E => f x) hcomp
  have hy := congrArg (fun f : ConvexSpace.AffineMap ℝ (ActualSimplex n) E => f y) hcomp
  change affineSimplex vtx (barycentricAffine σ x) =
    affineSimplex (subdivideVertices vtx σ) x at hx
  change affineSimplex vtx (barycentricAffine σ y) =
    affineSimplex (subdivideVertices vtx σ) y at hy
  rw [hx, hy]
  exact affineSimplex_dist_le _ _ (subdivideVertices_dist_le vtx D hv σ) x y

/-- Vertices after r genuine affine barycentric restrictions. -/
def iteratedVertices {n : ℕ} (vtx : Fin (n + 1) → E)
    (σ : ℕ → Equiv.Perm (Fin (n + 1))) : ℕ → (Fin (n + 1) → E) :=
  Nat.rec vtx (fun r previous => subdivideVertices previous (σ r))

/-- The geometric vertex mesh estimate is iterated, rather than assumed. -/
theorem iteratedVertices_dist_le {n : ℕ} (vtx : Fin (n + 1) → E) (D : ℝ)
    (hv : ∀ i j, dist (vtx i) (vtx j) ≤ D)
    (σ : ℕ → Equiv.Perm (Fin (n + 1))) (r : ℕ) (i j : Fin (n + 1)) :
    dist (iteratedVertices vtx σ r i) (iteratedVertices vtx σ r j) ≤
      meshRatio n ^ r * D := by
  induction r generalizing i j with
  | zero => simpa [iteratedVertices] using hv i j
  | succ r ih =>
    have hprev : ∀ a b, dist (iteratedVertices vtx σ r a)
        (iteratedVertices vtx σ r b) ≤ meshRatio n ^ r * D := by
      intro a b
      exact ih a b
    simpa [iteratedVertices, pow_succ, mul_assoc, mul_left_comm, mul_comm] using
      subdivideVertices_dist_le (iteratedVertices vtx σ r) (meshRatio n ^ r * D)
        hprev (σ r) i j

end NormedGeometry

/-- Composition of actual barycentric affine maps on the exact domain. -/
def iteratedAffine {n : ℕ} (σ : ℕ → Equiv.Perm (Fin (n + 1))) :
    ℕ → ConvexSpace.AffineMap ℝ (ActualSimplex n) (ActualSimplex n) :=
  Nat.rec (ConvexSpace.AffineMap.id _)
    (fun r previous => previous.comp (barycentricAffine (σ r)))

theorem continuous_iteratedAffine {n : ℕ} (σ : ℕ → Equiv.Perm (Fin (n + 1)))
    (r : ℕ) : Continuous (iteratedAffine σ r) := by
  induction r with
  | zero => exact continuous_id
  | succ r ih => exact ih.comp (continuous_barycentricAffine (σ r))

/-- The actual iterated cell as a continuous selfmap of the singular domain. -/
def iteratedContinuousMap {n : ℕ} (σ : ℕ → Equiv.Perm (Fin (n + 1))) (r : ℕ) :
    C(ActualSimplex n, ActualSimplex n) :=
  ⟨iteratedAffine σ r, continuous_iteratedAffine σ r⟩

section IteratedNormedGeometry

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] ConvexSpace.ofModule

/-- The recursive geometric vertices agree with the actual composed maps. -/
theorem affineSimplex_comp_iterated {n : ℕ} (vtx : Fin (n + 1) → E)
    (σ : ℕ → Equiv.Perm (Fin (n + 1))) (r : ℕ) :
    (affineSimplex vtx).comp (iteratedAffine σ r) =
      affineSimplex (iteratedVertices vtx σ r) := by
  induction r with
  | zero => simp [iteratedAffine, iteratedVertices]
  | succ r ih =>
    change (affineSimplex vtx).comp
        ((iteratedAffine σ r).comp (barycentricAffine (σ r))) =
      affineSimplex (subdivideVertices (iteratedVertices vtx σ r) (σ r))
    rw [← ConvexSpace.AffineMap.assoc, ih, affineSimplex_comp_barycentric]

/-- Every pair of points in every genuine r-fold cell has mesh ≤ q^r D. -/
theorem iteratedCell_dist_le {n : ℕ} (vtx : Fin (n + 1) → E) (D : ℝ)
    (hv : ∀ i j, dist (vtx i) (vtx j) ≤ D)
    (σ : ℕ → Equiv.Perm (Fin (n + 1))) (r : ℕ) (x y : ActualSimplex n) :
    dist (affineSimplex vtx (iteratedAffine σ r x))
      (affineSimplex vtx (iteratedAffine σ r y)) ≤ meshRatio n ^ r * D := by
  have hcomp := affineSimplex_comp_iterated vtx σ r
  have hx := congrArg (fun f : ConvexSpace.AffineMap ℝ (ActualSimplex n) E => f x) hcomp
  have hy := congrArg (fun f : ConvexSpace.AffineMap ℝ (ActualSimplex n) E => f y) hcomp
  change affineSimplex vtx (iteratedAffine σ r x) =
    affineSimplex (iteratedVertices vtx σ r) x at hx
  change affineSimplex vtx (iteratedAffine σ r y) =
    affineSimplex (iteratedVertices vtx σ r) y at hy
  rw [hx, hy]
  exact affineSimplex_dist_le _ _ (iteratedVertices_dist_le vtx D hv σ r) x y

end IteratedNormedGeometry

/-- The coordinate vertices of the SAME standard simplex, in its ambient sup norm. -/
def coordinateVertices (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) → ℝ :=
  Pi.single i 1

theorem affineSimplex_coordinateVertices {n : ℕ} (x : ActualSimplex n) :
    affineSimplex (coordinateVertices n) x = fun j => x.weights j := by
  classical
  ext j
  rw [affineSimplex_apply]
  simp [coordinateVertices, Finset.sum_apply, Pi.single_apply]

theorem coordinateVertices_dist_le (n : ℕ) (i j : Fin (n + 1)) :
    dist (coordinateVertices n i) (coordinateVertices n j) ≤ 1 := by
  rw [dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1)]
  intro k
  simp only [coordinateVertices, Pi.single_apply]
  split_ifs <;> norm_num [Real.dist_eq]

/-- Actual sup-norm mesh bound on exact StdSimplex weight coordinates. -/
theorem actualSimplex_iterated_mesh {n : ℕ}
    (σ : ℕ → Equiv.Perm (Fin (n + 1))) (r : ℕ) (x y : ActualSimplex n) :
    dist (fun j => (iteratedAffine σ r x).weights j)
      (fun j => (iteratedAffine σ r y).weights j) ≤ meshRatio n ^ r := by
  have h := iteratedCell_dist_le (coordinateVertices n) 1
    (coordinateVertices_dist_le n) σ r x y
  simpa only [affineSimplex_coordinateVertices, mul_one] using h

end KnotHolonomy.ProofExecution20261021.Task0304ActualBarycentricGeometry

attribute [local instance] Convexity.ConvexSpace.ofModule
