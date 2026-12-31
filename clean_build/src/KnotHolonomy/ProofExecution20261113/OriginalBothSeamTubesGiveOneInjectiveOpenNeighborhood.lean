import KnotHolonomy.ProofExecution20261113.OriginalEachSeamParametrizesItsEntireNormalBundle
import KnotHolonomy.ProofExecution20261113.OriginalSameBaselinePullsBackOnItsActualSeamTubes

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionNormalMetricSeam
open KnotHolonomy.Family.KnotTubularNeighborhood
open OriginalEachSeamParametrizesItsEntireNormalBundle
open OriginalSameBaselinePullsBackOnItsActualSeamTubes

namespace KnotHolonomy.ProofExecution20261113.OriginalBothSeamTubesGiveOneInjectiveOpenNeighborhood

local notation "IT" => sourceModel.prod 𝓘(ℝ, ℝ)

open private seamTubeChart seamTubeChart_eq seamTubeChart_mem_source
  seamTubeChart_targets_disjoint from
  KnotHolonomy.ProofExecution20261113.OriginalSameBaselinePullsBackOnItsActualSeamTubes

-- Given the normal coordinate j and an ambient chart b in those
-- coordinates, restrict b before composing with the inverse of j.
-- This is necessary since the prescribed equality is only over U.
private theorem transportRestriction :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ∀ (j : PartialDiffeomorph IT J
        (Source × Completion.SeamTime d) (NormalTotal d) ∞)
    (b : PartialDiffeomorph IT (𝓡 4)
        (Source × Completion.SeamTime d) (Completion.Ambient d) ∞)
    (O : Set (Source × Completion.SeamTime d))
    (F : NormalTotal d → Completion.Ambient d),
    j.source = Set.univ → IsOpen O →
    (∀ z ∈ O, F (j z) = b z) →
    let E := j '' (b.source ∩ O)
    IsOpen E ∧ Set.InjOn F E ∧ IsLocalDiffeomorphOn J (𝓡 4) ∞ F E ∧
      Set.MapsTo F E b.target := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  dsimp only
  intro j b O F hsource hO hF
  let E := j '' (b.source ∩ O)
  let b₀ := b.toOpenPartialHomeomorph.restrOpen O hO
  have hbs : b₀.source ⊆ b.source := fun _ hx => hx.1
  have hbt : b₀.target ⊆ b.target := fun _ hx => hx.1
  let b₁ : PartialDiffeomorph IT (𝓡 4)
      (Source × Completion.SeamTime d) (Completion.Ambient d) ∞ :=
    { toPartialEquiv := b₀.toPartialEquiv
      open_source := b₀.open_source
      open_target := b₀.open_target
      contMDiffOn_toFun := b.contMDiffOn_toFun.mono hbs
      contMDiffOn_invFun := b.contMDiffOn_invFun.mono hbt }
  let c := j.symm.trans b₁
  have hall (z : Source × Completion.SeamTime d) : z ∈ j.source := by
    rw [hsource]
    exact Set.mem_univ _
  have hdomain : E = c.source := by
    ext x
    change x ∈ j '' (b.source ∩ O) ↔
      x ∈ j.target ∧ j.symm x ∈ b.source ∩ O
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨j.map_source (hall z), ?_⟩
      have he : j.symm (j z) = z := j.left_inv (hall z)
      rw [he]
      exact hz
    · rintro ⟨hx, hz⟩
      exact ⟨j.symm x, hz, j.right_inv hx⟩
  have heq : Set.EqOn F c c.source := by
    intro x hx
    change x ∈ j.target ∧ j.symm x ∈ b.source ∩ O at hx
    change F x = b (j.symm x)
    have he : j (j.symm x) = x := j.right_inv hx.1
    exact (congrArg F he.symm).trans (hF (j.symm x) hx.2.2)
  have hinj : Set.InjOn F c.source :=
    heq.injOn_iff.mpr c.toPartialEquiv.injOn
  have hlocal : IsLocalDiffeomorphOn J (𝓡 4) ∞ F c.source := by
    intro x
    exact ⟨c, x.property, heq⟩
  have hmap : Set.MapsTo F E b.target := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hF z hz.2]
    exact b.map_source hz.1
  change IsOpen E ∧ Set.InjOn F E ∧ IsLocalDiffeomorphOn J (𝓡 4) ∞ F E ∧
    Set.MapsTo F E b.target
  refine ⟨?_, ?_, ?_, hmap⟩
  · rw [hdomain]
    exact c.open_source
  · rw [hdomain]
    exact hinj
  · rw [hdomain]
    exact hlocal

-- The base restriction does not involve the vector coordinate.
-- Hence the full radius of the original ambient chart is allowed
-- independently at each seam parameter lying over U.
private theorem oneSide :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ∀ (e : Bool) (U : Set (Completion.Surface d)), IsOpen U →
  ∀ (F : NormalTotal d → Completion.Ambient d),
    (∀ t : Circle × Completion.SeamTime d, seamSurface d e t ∈ U →
      ∀ v : Model 2, F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
        seamDiskMap d e t v) →
    ∃ E : Set (NormalTotal d),
      IsOpen E ∧ Set.InjOn F E ∧ IsLocalDiffeomorphOn J (𝓡 4) ∞ F E ∧
      Set.MapsTo F E (seamTubeChart d e).target ∧
      ∀ t : Circle × Completion.SeamTime d, seamSurface d e t ∈ U →
        ∀ v : Model 2, ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
          (⟨seamSurface d e t, seamNormalFrame d e t v⟩ : NormalTotal d) ∈ E := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  dsimp only
  intro e U hU F hdisk
  obtain ⟨j, hsource, _, hj⟩ :=
    the_seam_parametrizes_its_entire_normal_bundle d e
  let b := seamTubeChart d e
  let t : Source × Completion.SeamTime d → Circle × Completion.SeamTime d :=
    fun z => (z.1.1, z.2)
  let p := seamSurface d e ∘ t
  let O := p ⁻¹' U
  have ht : ContMDiff IT Completion.surfaceEndModel ∞ t :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  have hp : ContMDiff IT (𝓡 2) ∞ p := (seamSurface_smooth d e).comp ht
  have hO : IsOpen O := hU.preimage hp.continuous
  have hb : ∀ z ∈ O, F (j z) = b z := by
    intro z hz
    calc
      F (j z) = F ⟨seamSurface d e (t z), seamNormalFrame d e (t z) z.1.2⟩ :=
        congrArg F (hj z)
      _ = seamDiskMap d e (t z) z.1.2 := hdisk (t z) hz z.1.2
      _ = b z := (congrFun (seamTubeChart_eq d e) z).symm
  let E := j '' (b.source ∩ O)
  obtain ⟨hE, hinj, hloc, hmap⟩ :=
    transportRestriction d j b O F hsource hO hb
  refine ⟨E, hE, hinj, hloc, hmap, ?_⟩
  intro s hs v hv
  let z : Source × Completion.SeamTime d := ((s.1, v), s.2)
  have hz : z ∈ b.source := seamTubeChart_mem_source d e z hv
  have hzo : z ∈ O := hs
  exact ⟨z, ⟨hz, hzo⟩, hj z⟩

-- Distinct ends cannot collide because their ambient chart targets
-- are disjoint. This also gives disjointness of the two source pieces,
-- without an assumption about uniqueness of parameters across ends.
private theorem glueSides :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ∀ (F : NormalTotal d → Completion.Ambient d) (A B : Set (NormalTotal d)),
    Set.InjOn F A → Set.InjOn F B →
    IsLocalDiffeomorphOn J (𝓡 4) ∞ F A →
    IsLocalDiffeomorphOn J (𝓡 4) ∞ F B →
    Set.MapsTo F A (seamTubeChart d true).target →
    Set.MapsTo F B (seamTubeChart d false).target →
    Set.InjOn F (A ∪ B) ∧ IsLocalDiffeomorphOn J (𝓡 4) ∞ F (A ∪ B) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  dsimp only
  intro F A B ha hb hla hlb hma hmb
  have hdis : Disjoint (seamTubeChart d true).target (seamTubeChart d false).target :=
    seamTubeChart_targets_disjoint d
  have hsep : ∀ x ∈ A, ∀ y ∈ B, F x ≠ F y := by
    intro x hx y hy hxy
    have hxa : F x ∈ (seamTubeChart d true).target := hma hx
    have hyb : F y ∈ (seamTubeChart d false).target := hmb hy
    rw [hxy] at hxa
    exact Set.disjoint_left.mp hdis hxa hyb
  have hab : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    exact hsep x hx x hx' rfl
  constructor
  · exact (Set.injOn_union hab).mpr ⟨ha, hb, hsep⟩
  · intro x
    rcases x.property with hx | hx
    · exact hla ⟨x.val, hx⟩
    · exact hlb ⟨x.val, hx⟩

-- This includes the boundary at time zero. It uses the actual seam
-- parameter of the base point and the linearity of its ordered frame.
private theorem containsZero :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (U : Set (Completion.Surface d)) (E : Set (NormalTotal d)),
    closedEnds d ⊆ U → U ⊆ seamDomain d →
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
      ∀ v : Model 2, ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
        (⟨seamSurface d e t, seamNormalFrame d e t v⟩ : NormalTotal d) ∈ E) →
    ∀ p ∈ closedEnds d, (⟨p, 0⟩ : NormalTotal d) ∈ E := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro U E hclosed hsub hfull p hp
  have hpU : p ∈ U := hclosed hp
  have hps : p ∈ seamDomain d := hsub hpU
  obtain ⟨⟨e, t⟩, ht⟩ := seamParameter_exists d ⟨p, hps⟩
  change seamSurface d e t = p at ht
  subst p
  have hzero : ‖(0 : Model 2)‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) := by
    rw [norm_zero]
    exact tubeRadius_pos _
  have hmem := hfull e t hpU 0 hzero
  rw [map_zero] at hmem
  exact hmem

-- The two pieces are images of the original tube sources cut down
-- only in their base variables. The same union works for both ends
-- and for all vectors in their respective open disks.
theorem both_seam_tubes_give_one_injective_open_neighborhood :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ∀ (U : Set (Completion.Surface d)), IsOpen U → closedEnds d ⊆ U → U ⊆ seamDomain d →
  ∀ (F : NormalTotal d → Completion.Ambient d),
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
      ∀ v : Model 2, F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
        seamDiskMap d e t v) →
    ∃ E : Set (NormalTotal d),
      IsOpen E ∧ Set.InjOn F E ∧ IsLocalDiffeomorphOn J (𝓡 4) ∞ F E ∧
      (∀ p ∈ closedEnds d, (⟨p, 0⟩ : NormalTotal d) ∈ E) ∧
      ∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
        ∀ v : Model 2, ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
          (⟨seamSurface d e t, seamNormalFrame d e t v⟩ : NormalTotal d) ∈ E := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  dsimp only
  intro U hU hclosed hsub F hdisk
  obtain ⟨A, hA, hiA, hlA, hmA, hfullA⟩ :=
    oneSide d true U hU F (hdisk true)
  obtain ⟨B, hB, hiB, hlB, hmB, hfullB⟩ :=
    oneSide d false U hU F (hdisk false)
  let E := A ∪ B
  have hE : IsOpen E := hA.union hB
  obtain ⟨hinj, hlocal⟩ := glueSides d F A B hiA hiB hlA hlB hmA hmB
  have hfull : ∀ (e : Bool) (t : Circle × Completion.SeamTime d),
      seamSurface d e t ∈ U →
      ∀ v : Model 2, ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
        (⟨seamSurface d e t, seamNormalFrame d e t v⟩ : NormalTotal d) ∈ E := by
    intro e t ht v hv
    cases e
    · exact Or.inr (hfullB t ht v hv)
    · exact Or.inl (hfullA t ht v hv)
  have hzero : ∀ p ∈ closedEnds d, (⟨p, 0⟩ : NormalTotal d) ∈ E :=
    containsZero d U E hclosed hsub hfull
  exact ⟨E, hE, hinj, hlocal, hzero, hfull⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ∀ (U : Set (Completion.Surface d)), IsOpen U → closedEnds d ⊆ U → U ⊆ seamDomain d →
  ∀ (F : NormalTotal d → Completion.Ambient d),
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
      ∀ v : Model 2, F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
        seamDiskMap d e t v) →
    ∃ E : Set (NormalTotal d),
      IsOpen E ∧ Set.InjOn F E ∧ IsLocalDiffeomorphOn J (𝓡 4) ∞ F E ∧
      (∀ p ∈ closedEnds d, (⟨p, 0⟩ : NormalTotal d) ∈ E) ∧
      ∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
        ∀ v : Model 2, ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
          (⟨seamSurface d e t, seamNormalFrame d e t v⟩ : NormalTotal d) ∈ E := both_seam_tubes_give_one_injective_open_neighborhood

end KnotHolonomy.ProofExecution20261113.OriginalBothSeamTubesGiveOneInjectiveOpenNeighborhood
