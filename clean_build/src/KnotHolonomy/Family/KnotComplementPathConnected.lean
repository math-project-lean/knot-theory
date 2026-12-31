import KnotHolonomy.Family.KnotComplement
import KnotHolonomy.Unknotting.DiagramEquivalence.ManifoldSard
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Tactic.Module

/-!
# Actual path connectedness of a smooth knot's open complement

A stereographic pole is chosen outside the knot and both requested endpoints.
In its Euclidean chart, the forbidden full lines from either endpoint through
the smooth curve are images of two-dimensional manifolds. The existing Sard
theorem makes their union Haar-null. A generic midpoint supplies two actual
line-segment paths avoiding the curve. Their inverse-chart images are paths in
the genuine complement subtype.

No complement path connectedness, codimension-avoidance property, compact
exterior, peripheral structure, or group presentation is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped Manifold ContDiff

namespace KnotHolonomy.Family.KnotComplementPathConnected
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Unknotting.DiagramEquivalence

abbrev E3 := KnotHolonomy.Unknotting.SphereChart.E3

local instance : MeasurableSpace E3 := borel E3
local instance : BorelSpace E3 := ⟨rfl⟩

local instance : Fact (Module.finrank ℝ KnotHolonomy.Unknotting.SphereChart.E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Sard supplies an omitted pole different from two prescribed sphere points. -/
theorem representative_exists_omitted_point_ne_two (K : Representative) (x y : S3) :
    ∃ p : S3, p ≠ x ∧ p ≠ y ∧ p ∉ range K := by
  let e := stereographic' 3 x
  let U : TopologicalSpace.Opens Circle :=
    ⟨{c | K c ≠ x}, isOpen_ne_fun (map_continuous K) continuous_const⟩
  let g : U → E3 := fun c => e (K c)
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ S3 := by
    apply IsManifold.subset_maximalAtlas
    exact ⟨x, rfl⟩
  have hg : ContMDiff (𝓡 1) (𝓡 3) ∞ g := by
    intro c
    have hc : K (c : Circle) ∈ e.source := by
      rw [show e.source = {x}ᶜ from stereographic'_source x]
      exact c.property
    exact (contMDiffAt_of_mem_maximalAtlas he hc).comp c
      ((K.contMDiff.comp contMDiff_subtype_val).contMDiffAt)
  have hcrit : ∀ c : U, ¬ Surjective (mfderiv (𝓡 1) (𝓡 3) g c) := by
    intro c hs
    have hle := LinearMap.finrank_le_finrank_of_surjective
      (f := (mfderiv (𝓡 1) (𝓡 3) g c).toLinearMap) hs
    change Module.finrank ℝ E3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) at hle
    simp at hle
  have hne : ({e y}ᶜ : Set E3).Nonempty := by
    obtain ⟨z, hz⟩ := exists_ne (e y)
    exact ⟨z, hz⟩
  obtain ⟨z, hz, hzy⟩ := (dense_manifold_regularValues hg).exists_mem_open
    (isClosed_singleton.isOpen_compl) hne
  let p : S3 := e.symm z
  have hp : p ∈ e.source := e.map_target (by simp [e])
  refine ⟨p, ?_, ?_, ?_⟩
  · simpa [e] using hp
  · intro hpy
    have hze : z = e y := by
      calc
        z = e (e.symm z) := (e.right_inv (by simp [e])).symm
        _ = e y := congrArg e hpy
    exact hzy hze
  · rintro ⟨c, hcp⟩
    have hcx : K c ≠ x := by
      rw [hcp]
      simpa [e] using hp
    let c' : U := ⟨c, hcx⟩
    have hcz : g c' = z := by
      change e (K c) = z
      rw [hcp]
      exact e.right_inv (by simp [e])
    exact hcrit c' (hz c' hcz)

/-- Full lines from a point through a smooth curve, with genuine real parameters. -/
def forbiddenLines (f : Circle → E3) (a : E3) (q : ℝ × Circle) : E3 :=
  a + q.1 • (f q.2 - a)

theorem forbiddenLines_smooth {f : Circle → E3}
    (hf : ContMDiff (𝓡 1) (𝓡 3) ∞ f) (a : E3) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 1)) (𝓡 3) ∞ (forbiddenLines f a) :=
  contMDiff_const.add (contMDiff_fst.smul ((hf.comp contMDiff_snd).sub contMDiff_const))

/-- The forbidden line set is Haar-null because its source dimension is two. -/
theorem forbiddenLines_null {f : Circle → E3}
    (hf : ContMDiff (𝓡 1) (𝓡 3) ∞ f) (a : E3) :
    MeasureTheory.Measure.addHaar (range (forbiddenLines f a)) = 0 := by
  have hcrit : ∀ q : ℝ × Circle,
      ¬ Surjective (mfderiv ((𝓘(ℝ, ℝ)).prod (𝓡 1)) (𝓡 3) (forbiddenLines f a) q) := by
    intro q hs
    have hle := LinearMap.finrank_le_finrank_of_surjective
      (f := (mfderiv ((𝓘(ℝ, ℝ)).prod (𝓡 1)) (𝓡 3) (forbiddenLines f a) q).toLinearMap) hs
    change Module.finrank ℝ E3 ≤ Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 1)) at hle
    simp [Module.finrank_prod] at hle
  have hset : {q | ¬ Surjective (mfderiv ((𝓘(ℝ, ℝ)).prod (𝓡 1)) (𝓡 3)
      (forbiddenLines f a) q)} = univ := by
    ext q
    simp [hcrit q]
  simpa only [hset, image_univ] using
    addHaar_image_manifold_criticalPoints_eq_zero (ν := MeasureTheory.Measure.addHaar)
      (forbiddenLines_smooth hf a)

/-- A segment to a point outside all forbidden lines cannot meet the curve. -/
theorem segment_avoids {f : Circle → E3} {a z : E3}
    (ha : a ∉ range f) (hz : z ∉ range (forbiddenLines f a)) :
    ∀ t : unitInterval, Path.segment a z t ∉ range f := by
  intro t ⟨c, hc⟩
  by_cases ht : (t : ℝ) = 0
  · apply ha
    refine ⟨c, ?_⟩
    simpa [Path.segment_apply, AffineMap.lineMap_apply_module, ht] using hc
  · apply hz
    refine ⟨((t : ℝ)⁻¹, c), ?_⟩
    have hc' : f c = (1 - (t : ℝ)) • a + (t : ℝ) • z := by
      simpa only [Path.segment_apply, AffineMap.lineMap_apply_module] using hc
    have hdiff : f c - a = (t : ℝ) • (z - a) := by
      rw [hc']
      module
    calc
      forbiddenLines f a ((t : ℝ)⁻¹, c) = a + (t : ℝ)⁻¹ • (f c - a) := rfl
      _ = a + ((t : ℝ)⁻¹ * (t : ℝ)) • (z - a) := by rw [hdiff, smul_smul]
      _ = z := by rw [inv_mul_cancel₀ ht, one_smul]; abel

/-- Two actual segments through a common generic midpoint avoid a smooth curve. -/
theorem euclidean_joinedIn {f : Circle → E3}
    (hf : ContMDiff (𝓡 1) (𝓡 3) ∞ f) {a b : E3}
    (ha : a ∉ range f) (hb : b ∉ range f) : JoinedIn (range f)ᶜ a b := by
  have hnull : MeasureTheory.Measure.addHaar
      (range (forbiddenLines f a) ∪ range (forbiddenLines f b)) = 0 :=
    measure_union_null (forbiddenLines_null hf a) (forbiddenLines_null hf b)
  have hd : Dense (range (forbiddenLines f a) ∪ range (forbiddenLines f b))ᶜ :=
    interior_eq_empty_iff_dense_compl.mp (Measure.interior_eq_empty_of_null hnull)
  obtain ⟨z, hz⟩ := hd.nonempty
  have hza : z ∉ range (forbiddenLines f a) := fun h => hz (Or.inl h)
  have hzb : z ∉ range (forbiddenLines f b) := fun h => hz (Or.inr h)
  have hAz : JoinedIn (range f)ᶜ a z := ⟨Path.segment a z, segment_avoids ha hza⟩
  have hBz : JoinedIn (range f)ᶜ b z := ⟨Path.segment b z, segment_avoids hb hzb⟩
  exact hAz.trans hBz.symm

/-- Any two actual complement points are joined by an actual continuous path. -/
theorem joined (K : Representative) (a b : KnotComplement.Complement K) : Joined a b := by
  obtain ⟨pole, hpa, hpb, hpK⟩ := representative_exists_omitted_point_ne_two K (a : S3) (b : S3)
  let e := stereographic' 3 pole
  let f : Circle → E3 := fun c => e (K c)
  have hKsource : ∀ c : Circle, K c ∈ e.source := by
    intro c
    rw [show e.source = {pole}ᶜ from stereographic'_source pole]
    intro hc
    exact hpK ⟨c, hc⟩
  have hasource : (a : S3) ∈ e.source := by simpa [e, ne_comm] using hpa
  have hbsource : (b : S3) ∈ e.source := by simpa [e, ne_comm] using hpb
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ S3 := by
    apply IsManifold.subset_maximalAtlas
    exact ⟨pole, rfl⟩
  have hf : ContMDiff (𝓡 1) (𝓡 3) ∞ f := by
    intro c
    exact (contMDiffAt_of_mem_maximalAtlas he (hKsource c)).comp c K.contMDiff.contMDiffAt
  have ha : e (a : S3) ∉ range f := by
    rintro ⟨c, hc⟩
    exact a.property ⟨c, e.injOn (hKsource c) hasource hc⟩
  have hb : e (b : S3) ∉ range f := by
    rintro ⟨c, hc⟩
    exact b.property ⟨c, e.injOn (hKsource c) hbsource hc⟩
  obtain ⟨γ, hγ⟩ := euclidean_joinedIn hf ha hb
  have hes : Continuous e.symm := by
    apply continuousOn_univ.mp
    simpa [e] using e.continuousOn_symm
  have hinv : ∀ z : E3, z ∉ range f → e.symm z ∉ range K := by
    intro z hz ⟨c, hc⟩
    apply hz
    refine ⟨c, ?_⟩
    change e (K c) = z
    rw [hc]
    exact e.right_inv (by simp [e])
  refine ⟨{ toFun := fun t => ⟨e.symm (γ t), hinv _ (hγ t)⟩
            continuous_toFun := (hes.comp γ.continuous).subtype_mk _
            source' := ?_
            target' := ?_ }⟩
  · apply Subtype.ext
    change e.symm (γ 0) = (a : S3)
    rw [γ.source]
    exact e.left_inv hasource
  · apply Subtype.ext
    change e.symm (γ 1) = (b : S3)
    rw [γ.target]
    exact e.left_inv hbsource

/-- Unconditional path connectedness of the genuine open knot complement. -/
instance complement_pathConnected (K : Representative) :
    PathConnectedSpace (KnotComplement.Complement K) where
  nonempty := KnotComplement.complement_nonempty K
  joined := joined K

/-- A chosen actual path, obtained from the constructed joining theorem. -/
def path (K : Representative) (a b : KnotComplement.Complement K) : Path a b :=
  (joined K a b).somePath

/-- Basepoint comparison uses a genuine complement path, not a new assumption. -/
def basedGroupEquiv (K : Representative) (a b : KnotComplement.Complement K) :
    KnotComplement.basedGroup K a ≃* KnotComplement.basedGroup K b :=
  FundamentalGroup.fundamentalGroupMulEquivOfPath (path K a b)

end KnotHolonomy.Family.KnotComplementPathConnected

