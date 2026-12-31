import KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreHasItsActualUncutSpatialDifference

noncomputable section

open Set Function Filter Manifold
open scoped _root_.Topology Manifold ContDiff EuclideanSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open Pro002Resume.OriginalEndSmoothMap

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualKnotPoleIsOneSmoothChartForTheWholeOpenCylinder

open KnotHolonomy.Family.KnotComplement

/- The choice of pole uses the representative itself. The complement of
   its entire image therefore lies in the source of a single sphere chart. -/
private theorem inPoleSource (L : Representative) (y : KnotHolonomy.Family.KnotComplement.Complement L) :
    y.val ∈ (stereographic' 3 (L (1 : Circle))).source := by
  rw [stereographic'_source]
  change y.val ≠ L (1 : Circle)
  intro h
  exact point_not_mem_image y ⟨1, h.symm⟩

private theorem poleAtlas (L : Representative) :
    stereographic' 3 (L (1 : Circle)) ∈
      IsManifold.maximalAtlas (𝓡 3) ∞ KnotHolonomy.Unknotting.KnotType.S3 :=
  IsManifold.subset_maximalAtlas ⟨L (1 : Circle), rfl⟩

private theorem smoothPoleProjection (L : Representative) :
    let a := stereographic' 3 (L (1 : Circle))
    ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y : KnotHolonomy.Family.KnotComplement.Complement L => a y.val) := by
  intro a
  have ha : ContMDiffOn (𝓡 3) (𝓡 3) ∞ a a.source :=
    contMDiffOn_of_mem_maximalAtlas (poleAtlas L)
  have hi : ContMDiff (𝓡 3) (𝓡 3) ∞
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement L → KnotHolonomy.Unknotting.KnotType.S3) :=
    contMDiff_subtype_val
  exact ha.comp_contMDiff hi (inPoleSource L)

private theorem smoothSphereReturn (L : Representative) :
    let a := stereographic' 3 (L (1 : Circle))
    ContMDiff (𝓡 3) (𝓡 3) ∞ a.symm := by
  intro a
  have ht : a.target = univ := stereographic'_target _
  apply contMDiffOn_univ.mp
  rw [← ht]
  exact contMDiffOn_symm_of_mem_maximalAtlas (poleAtlas L)

/-- The image condition removes precisely the other points of the knot
from the Euclidean target of stereographic projection. -/
private theorem poleRange (L : Representative) :
    let a := stereographic' 3 (L (1 : Circle))
    let σ := fun y : KnotHolonomy.Family.KnotComplement.Complement L => a y.val
    range σ = a.symm ⁻¹' (range L)ᶜ := by
  intro a σ
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    change a.symm (a y.val) ∉ range L
    rw [a.left_inv (inPoleSource L y)]
    exact point_not_mem_image y
  · intro hz
    have ht : z ∈ a.target := by
      rw [show a.target = univ from stereographic'_target _]
      exact mem_univ _
    let y : KnotHolonomy.Family.KnotComplement.Complement L := ⟨a.symm z, hz⟩
    exact ⟨y, a.right_inv ht⟩

private theorem openPoleRange (L : Representative) :
    let a := stereographic' 3 (L (1 : Circle))
    let σ := fun y : KnotHolonomy.Family.KnotComplement.Complement L => a y.val
    IsOpen (range σ) := by
  intro a σ
  have he : range σ = a.symm ⁻¹' (range L)ᶜ := poleRange L
  rw [he]
  exact (complement_isOpen L).preimage (smoothSphereReturn L).continuous

/-- The extension outside the coordinate image is immaterial. All its
smoothness claims are restricted to the actual image. -/
private theorem liftSphereReturn (L : Representative) :
    let a := stereographic' 3 (L (1 : Circle))
    let σ := fun y : KnotHolonomy.Family.KnotComplement.Complement L => a y.val
    ∃ τ : Model 3 → KnotHolonomy.Family.KnotComplement.Complement L,
      LeftInverse τ σ ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ τ (range σ) := by
  classical
  intro a σ
  let W := a.symm ⁻¹' (range L)ᶜ
  have he : range σ = W := poleRange L
  let o := Classical.choice (complement_nonempty L)
  let τ : Model 3 → KnotHolonomy.Family.KnotComplement.Complement L :=
    fun z => if h : z ∈ W then ⟨a.symm z, h⟩ else o
  have hval : ∀ z ∈ range σ, (τ z).val = a.symm z := by
    intro z hz
    have hw : z ∈ W := he ▸ hz
    simp only [τ, hw, ↓reduceDIte]
  refine ⟨τ, ?_, ?_⟩
  · intro y
    apply Subtype.ext
    rw [hval (σ y) (mem_range_self y)]
    exact a.left_inv (inPoleSource L y)
  · have hs : ContMDiffOn (𝓡 3) (𝓡 3) ∞
        (Subtype.val ∘ τ) (range σ) :=
      (smoothSphereReturn L).contMDiffOn.congr hval
    intro z hz
    exact (ContMDiffWithinAt.subtypeVal_comp_iff
      (complementOpen L) τ (range σ) z).mp (hs z hz)

private theorem smoothProductCoordinates (K : Representative) (e : Bool)
    (σ : EndBase K e → Model 3)
    (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ σ) :
    let B := EndBase K e × ↥Completion.PositiveTime
    ContMDiff Completion.ambientEndModel 𝓘(ℝ, ℝ × Model 3) ∞
      (fun p : B => (p.2.val, σ p.1)) := by
  intro B
  have hy : ContMDiff Completion.ambientEndModel (𝓡 3) ∞
      (Prod.fst : B → EndBase K e) :=
    contMDiff_fst
  have ht : ContMDiff Completion.ambientEndModel 𝓘(ℝ, ℝ) ∞
      (Prod.snd : B → ↥Completion.PositiveTime) :=
    contMDiff_snd
  have hv : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (Subtype.val : ↥Completion.PositiveTime → ℝ) :=
    contMDiff_subtype_val
  exact (hv.comp ht).prodMk_space (hs.comp hy)

/-- On the open time interval the lifted clock is just the first
projection. No differentiability at the cut is used. -/
private theorem smoothPositiveClock (V : Set (Model 3)) :
    let F := ℝ × Model 3
    let D := Ioi (1 : ℝ) ×ˢ V
    let t : F → ↥Completion.PositiveTime :=
      fun z => ⟨max 1 z.1, by
          change 0 < max (1 : ℝ) z.1
          exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩
    ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ t D := by
  intro F D t
  have hfst : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (Prod.fst : F → ℝ) :=
    contDiff_fst.contMDiff
  have hval : ∀ z ∈ D, (Subtype.val ∘ t) z = z.1 := by
    intro z hz
    have h : (1 : ℝ) < z.1 := hz.1
    exact max_eq_right h.le
  have ht : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (Subtype.val ∘ t) D :=
    hfst.contMDiffOn.congr hval
  intro z hz
  exact (ContMDiffWithinAt.subtypeVal_comp_iff
    Completion.PositiveTime t D z).mp (ht z hz)

private theorem smoothCylinderReturn (K : Representative) (e : Bool)
    (V : Set (Model 3)) (τ : Model 3 → EndBase K e)
    (hτ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ τ V) :
    let F := ℝ × Model 3
    let I := 𝓘(ℝ, F)
    let D := Ioi (1 : ℝ) ×ˢ V
    let t : F → ↥Completion.PositiveTime :=
      fun z => ⟨max 1 z.1, by
          change 0 < max (1 : ℝ) z.1
          exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩
    ContMDiffOn I Completion.ambientEndModel ∞
      (fun z : F => (τ z.2, t z)) D := by
  intro F I D t
  have hsnd : ContMDiff I (𝓡 3) ∞ (Prod.snd : F → Model 3) :=
    contDiff_snd.contMDiff
  have hm : MapsTo (Prod.snd : F → Model 3) D V := by
    intro z hz
    exact hz.2
  have hy : ContMDiffOn I (𝓡 3) ∞ (τ ∘ Prod.snd) D :=
    hτ.comp hsnd.contMDiffOn hm
  have ht : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ t D :=
    smoothPositiveClock V
  exact hy.prodMk ht

private theorem cylinderInverseLaws (K : Representative) (e : Bool)
    (σ : EndBase K e → Model 3) (τ : Model 3 → EndBase K e)
    (hleft : LeftInverse τ σ) :
    let B := EndBase K e × ↥Completion.PositiveTime
    let F := ℝ × Model 3
    let Λ := fun p : B => (p.2.val, σ p.1)
    let D := Ioi (1 : ℝ) ×ˢ range σ
    let κ := fun z : F =>
      (τ z.2, (⟨max 1 z.1, by
          change 0 < max (1 : ℝ) z.1
          exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : ↥Completion.PositiveTime))
    (∀ z ∈ D, Λ (κ z) = z) ∧
    ∀ p : B, 1 < p.2.val → κ (Λ p) = p := by
  intro B F Λ D κ
  have hright : ∀ x ∈ range σ, σ (τ x) = x := by
    rintro _ ⟨y, rfl⟩
    rw [hleft y]
  constructor
  · intro z hz
    have ht : (1 : ℝ) < z.1 := hz.1
    apply Prod.ext
    · exact max_eq_right ht.le
    · exact hright z.2 hz.2
  · intro p hp
    apply Prod.ext
    · exact hleft p.1
    · apply Subtype.ext
      exact max_eq_right hp.le

/-- One actual pole for each end, the literal positive clock and the
actual inclusion into the complement of the completed surface. -/
theorem the_actual_knot_pole_is_one_smooth_chart_for_the_whole_open_cylinder :
    ∀ {K : Representative} {disk : ImmersedDisk K}
      (G : Completion.Geometry disk) (e : Bool),
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Y := EndBase K e
    let T := ↥Completion.PositiveTime
    let F := ℝ × Model 3
    let I := 𝓘(ℝ, F)
    let B := Y × T
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let Λ := fun p : B => (p.2.val, σ p.1)
    let D := Ioi (1 : ℝ) ×ˢ range σ
    let j := actualEndMap G e
    Injective σ ∧ IsOpen (range σ) ∧
    ContMDiff (𝓡 3) (𝓡 3) ∞ σ ∧
    ContMDiff Completion.ambientEndModel I ∞ Λ ∧
    ∃ τ : Model 3 → Y,
      LeftInverse τ σ ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ τ (range σ) ∧
      let κ := fun z : F =>
        (τ z.2, (⟨max 1 z.1, by
          change 0 < max (1 : ℝ) z.1
          exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
      ContMDiffOn I Completion.ambientEndModel ∞ κ D ∧
      ContMDiffOn I (𝓡 4) ∞ (j ∘ κ) D ∧
      (∀ z ∈ D, Λ (κ z) = z) ∧
      ∀ p : B, 1 < p.2.val → κ (Λ p) = p := by
  intro K disk G e
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro Y T F I B σ Λ D j
  let L := ASDGeometry.endKnot (K := K) e
  have ho : IsOpen (range σ) := openPoleRange L
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ σ :=
    smoothPoleProjection L
  obtain ⟨τ, hleft, hτ⟩ := liftSphereReturn L
  have hΛ : ContMDiff Completion.ambientEndModel I ∞ Λ :=
    smoothProductCoordinates K e σ hs
  refine ⟨hleft.injective, ho, hs, hΛ, τ, hleft, hτ, ?_⟩
  intro κ
  have hκ : ContMDiffOn I Completion.ambientEndModel ∞ κ D :=
    smoothCylinderReturn K e (range σ) τ hτ
  have hj : ContMDiff Completion.ambientEndModel (𝓡 4) ∞ j :=
    actualEndMap_smooth G e
  exact ⟨hκ, hj.comp_contMDiffOn hκ, cylinderInverseLaws K e σ τ hleft⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K}
      (G : Completion.Geometry disk) (e : Bool),
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Y := EndBase K e
    let T := ↥Completion.PositiveTime
    let F := ℝ × Model 3
    let I := 𝓘(ℝ, F)
    let B := Y × T
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let Λ := fun p : B => (p.2.val, σ p.1)
    let D := Ioi (1 : ℝ) ×ˢ range σ
    let j := actualEndMap G e
    Injective σ ∧ IsOpen (range σ) ∧
    ContMDiff (𝓡 3) (𝓡 3) ∞ σ ∧
    ContMDiff Completion.ambientEndModel I ∞ Λ ∧
    ∃ τ : Model 3 → Y,
      LeftInverse τ σ ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ τ (range σ) ∧
      let κ := fun z : F =>
        (τ z.2, (⟨max 1 z.1, by
          change 0 < max (1 : ℝ) z.1
          exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
      ContMDiffOn I Completion.ambientEndModel ∞ κ D ∧
      ContMDiffOn I (𝓡 4) ∞ (j ∘ κ) D ∧
      (∀ z ∈ D, Λ (κ z) = z) ∧
      ∀ p : B, 1 < p.2.val → κ (Λ p) = p := the_actual_knot_pole_is_one_smooth_chart_for_the_whole_open_cylinder

end KnotHolonomy.ProofExecution20261113.OriginalTheActualKnotPoleIsOneSmoothChartForTheWholeOpenCylinder
