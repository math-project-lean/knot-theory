import KnotHolonomy.ProofExecution20261113.OriginalTubularInverseReadsBothFullOpenEndDisks
import KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalBundleHasSmoothQuotientCharts
import KnotHolonomy.ProofExecution20261113.OriginalSeamCutoffLeavesAFiniteNormalChartCover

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
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionNormalMetricSeam
open CompletionNativeEndNormalMetric
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open OriginalTubularInverseReadsBothFullOpenEndDisks
open OriginalCompletedNormalBundleHasSmoothQuotientCharts
open OriginalSeamCutoffLeavesAFiniteNormalChartCover

namespace KnotHolonomy.ProofExecution20261113.OriginalTubularInverseHasUniformQuadraticSublevelsOnCompactSets

open private compactCore from
  KnotHolonomy.ProofExecution20261113.OriginalSeamCutoffLeavesAFiniteNormalChartCover

section Compactness

variable {B X : Type} [TopologicalSpace B]

-- Finite unions of base neighborhoods only cost a minimum of two
-- thresholds. This formulation works for the empty compact set too.
private theorem commonThreshold (projBase : X → B) (q : X → ℝ) (S : Set X)
    (hlocal : ∀ a : B, ∃ U ∈ 𝓝 a, ∃ δ : ℝ, 0 < δ ∧
      ∀ x : X, projBase x ∈ U → q x < δ → x ∈ S)
    (C : Set B) (hc : IsCompact C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, projBase x ∈ C → q x < ε → x ∈ S := by
  let P := fun A : Set B => ∃ ε : ℝ, 0 < ε ∧
    ∀ x : X, projBase x ∈ A → q x < ε → x ∈ S
  refine hc.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun _ h => False.elim h⟩
  · intro A D hsub hD
    obtain ⟨ε, hε, h⟩ := hD
    exact ⟨ε, hε, fun x hx => h x (hsub hx)⟩
  · intro A D hA hD
    obtain ⟨δ, hδ, hd⟩ := hA
    obtain ⟨ε, hε, he⟩ := hD
    refine ⟨min δ ε, lt_min hδ hε, ?_⟩
    intro x hx hq
    rcases hx with ha | hb
    · exact hd x ha (hq.trans_le (min_le_left _ _))
    · exact he x hb (hq.trans_le (min_le_right _ _))
  · intro a _
    obtain ⟨U, hu, h⟩ := hlocal a
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hu, h⟩

-- The pullback need only be continuous at the sphere in the central
-- fiber. Its behavior outside the base of the trivialization is immaterial.
private theorem uniformOnSphere (a : B) (Q : B × Model 2 → ℝ)
    (hcont : ∀ v : Model 2, ContinuousAt Q (a,v))
    (hpos : ∀ v : Model 2, v ≠ 0 → 0 < Q (a,v)) :
    ∃ U ∈ 𝓝 a, ∃ c : ℝ, 0 < c ∧
      ∀ p ∈ U, ∀ v : Model 2, ‖v‖ = 1 → c ≤ Q (p,v) := by
  let A : Set B := {a}
  let S := Metric.sphere (0 : Model 2) 1
  have ha : IsCompact A := isCompact_singleton
  have hs : IsCompact S := isCompact_sphere _ _
  have hQ : ∀ y ∈ A ×ˢ S, ContinuousAt Q y := by
    rintro ⟨p,v⟩ ⟨hp,_⟩
    have h : p = a := hp
    subst p
    exact hcont v
  have hpositive : ∀ y ∈ A ×ˢ S, 0 < Q y := by
    rintro ⟨p,v⟩ ⟨hp,hv⟩
    have h : p = a := hp
    subst p
    apply hpos
    intro he
    have hnorm : dist v 0 = 1 := hv
    rw [he, dist_self] at hnorm
    exact zero_ne_one hnorm
  have hcon : ContinuousOn Q (A ×ˢ S) :=
    fun y hy => (hQ y hy).continuousWithinAt
  obtain ⟨m, hm, hmin⟩ := (ha.prod hs).exists_forall_le' hcon hpositive
  obtain ⟨c, hc, hcm⟩ := exists_between hm
  let O := interior (Q ⁻¹' Ioi c)
  have hsub : A ×ˢ S ⊆ O := by
    intro y hy
    have hy' : Q y ∈ Ioi c := hcm.trans_le (hmin y hy)
    exact mem_interior_iff_mem_nhds.mpr
      ((hQ y hy).preimage_mem_nhds (isOpen_Ioi.mem_nhds hy'))
  obtain ⟨U,V,hu,_,hau,hsv,huv⟩ :=
    generalized_tube_lemma ha hs (show IsOpen O from isOpen_interior) hsub
  refine ⟨U, hu.mem_nhds (hau (mem_singleton a)), c, hc, ?_⟩
  intro p hp v hv
  have hv' : v ∈ S := by
    change dist v 0 = 1
    rw [dist_zero_right, hv]
  have hmem : (p,v) ∈ O := huv ⟨hp, hsv hv'⟩
  have hlt : c < Q (p,v) := (show (p,v) ∈ Q ⁻¹' Ioi c from interior_subset hmem)
  exact hlt.le

variable [TopologicalSpace X]

-- An open set about the zero vector contains a product of a neighborhood
-- and a Euclidean ball in the chosen local coordinates.
private theorem localBall (a : B) (j : B × Model 2 → X)
    (hj : ContinuousAt j (a,0)) (S : Set X) (ho : IsOpen S)
    (hz : j (a,0) ∈ S) :
    ∃ U ∈ 𝓝 a, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ p ∈ U, ∀ v : Model 2, ‖v‖ < ρ → j (p,v) ∈ S := by
  let O := interior (j ⁻¹' S)
  have hsub : ({a} : Set B) ×ˢ ({0} : Set (Model 2)) ⊆ O := by
    rintro ⟨p,v⟩ ⟨hp,hv⟩
    have h : p = a := hp
    have h' : v = 0 := hv
    subst p
    subst v
    exact mem_interior_iff_mem_nhds.mpr
      (hj.preimage_mem_nhds (ho.mem_nhds hz))
  obtain ⟨U,V,hu,hv,hau,hzv,huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_singleton
      (show IsOpen O from isOpen_interior) hsub
  obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp hv 0 (hzv (mem_singleton 0))
  refine ⟨U, hu.mem_nhds (hau (mem_singleton a)), ρ, hρ, ?_⟩
  intro p hp v hnorm
  have hv' : v ∈ V := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    exact hnorm
  have hmem : (p,v) ∈ O := huv ⟨hp,hv'⟩
  exact (show (p,v) ∈ j ⁻¹' S from interior_subset hmem)

end Compactness

-- The homogeneity hypothesis only involves scalar multiples in one
-- fiber. In particular no polarization or triangle inequality is needed.
private theorem belowRadius (Q : Model 2 → ℝ) (ρ c : ℝ)
    (hρ : 0 < ρ) (hc : 0 < c)
    (hs : ∀ v : Model 2, ‖v‖ = 1 → c ≤ Q v)
    (hscale : ∀ (v : Model 2) (t : ℝ), Q (t • v) = t ^ 2 * Q v)
    (v : Model 2) (hv : Q v < ρ ^ 2 * c) :
    ‖v‖ < ρ := by
  by_cases h : v = 0
  · rw [h, norm_zero]
    exact hρ
  let w : Model 2 := ‖v‖⁻¹ • v
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have hw : ‖w‖ = 1 := by
    rw [show w = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hn]
  have hrec : ‖v‖ • w = v := by
    rw [show w = ‖v‖⁻¹ • v from rfl, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hval : Q v = ‖v‖ ^ 2 * Q w :=
    (congrArg Q hrec).symm.trans (hscale w ‖v‖)
  by_contra! hlarge
  apply hv.not_ge
  calc
    ρ ^ 2 * c ≤ ‖v‖ ^ 2 * c :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ.le hlarge 2) hc.le
    _ ≤ ‖v‖ ^ 2 * Q w := mul_le_mul_of_nonneg_left (hs w hw) (sq_nonneg _)
    _ = Q v := hval.symm

-- At a central base point use the actual inverse of the quotient
-- trivialization, including its values on neighboring fibers.
set_option maxHeartbeats 600000 in
private theorem localSublevel :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  ∀ S : Set (NormalTotal d), IsOpen S →
    (∀ p, (⟨p,0⟩ : NormalTotal d) ∈ S) →
    ∀ q : NormalTotal d → ℝ, Continuous q →
        (∀ p (u : CompletedNormalFiber d p), u ≠ 0 → 0 < q ⟨p,u⟩) →
        (∀ p (u : CompletedNormalFiber d p) (t : ℝ),
          q ⟨p,t • u⟩ = t ^ 2 * q ⟨p,u⟩) →
    ∀ a : Completion.Surface d, ∃ U ∈ 𝓝 a, ∃ δ : ℝ, 0 < δ ∧
      ∀ x : NormalTotal d, x.proj ∈ U → q x < δ → x ∈ S := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro S ho hz q hq hpos hscale a
  let e := quotientTrivialization d a
  let j : Completion.Surface d × Model 2 → NormalTotal d :=
    e.toOpenPartialHomeomorph.symm
  obtain ⟨_, _, _, _, _, _, hcharts⟩ :=
    the_completed_normal_bundle_has_smooth_quotient_charts d
  obtain ⟨_, hopen, ha, _, _, _, _, _, _, hsmooth, hvalues⟩ := hcharts a
  have hj : ∀ v : Model 2, ContinuousAt j (a,v) :=
    fun v => (hsmooth a ha v).continuousAt
  have hjz : j (a,0) ∈ S := by
    have hzero : j (a,0) = (⟨a,0⟩ : NormalTotal d) :=
      (hvalues a ha).2.2.2
    rw [hzero]
    exact hz a
  obtain ⟨U, hu, ρ, hρ, hball⟩ := localBall a j (hj 0) S ho hjz
  let Q : Completion.Surface d × Model 2 → ℝ := q ∘ j
  have hQ : ∀ v : Model 2, ContinuousAt Q (a,v) :=
    fun v => hq.continuousAt.comp (hj v)
  have hQpos : ∀ v : Model 2, v ≠ 0 → 0 < Q (a,v) := by
    intro v hv
    let L := localFiberEquiv d a a ha
    have hjv : j (a,v) = (⟨a,L.symm v⟩ : NormalTotal d) :=
      (hvalues a ha).2.1 v
    change 0 < q (j (a,v))
    rw [hjv]
    apply hpos
    intro he
    apply hv
    exact L.symm.injective (he.trans (map_zero L.symm).symm)
  obtain ⟨V, hv, c, hc, hunit⟩ := uniformOnSphere a Q hQ hQpos
  refine ⟨localBaseSet d a ∩ (U ∩ V),
    inter_mem (hopen.mem_nhds ha) (inter_mem hu hv),
    ρ ^ 2 * c, mul_pos (pow_pos hρ 2) hc, ?_⟩
  rintro ⟨p,u⟩ ⟨hp,hpu,hpv⟩ hsmall
  let L := localFiberEquiv d a p hp
  have hjp : ∀ v : Model 2, j (p,v) = (⟨p,L.symm v⟩ : NormalTotal d) :=
    (hvalues p hp).2.1
  have hrec : j (p,L u) = (⟨p,u⟩ : NormalTotal d) := by
    rw [hjp, L.symm_apply_apply]
  have hhom : ∀ (v : Model 2) (t : ℝ), Q (p,t • v) = t ^ 2 * Q (p,v) := by
    intro v t
    change q (j (p,t • v)) = t ^ 2 * q (j (p,v))
    rw [hjp, hjp, map_smul]
    exact hscale p (L.symm v) t
  have hbound : Q (p,L u) < ρ ^ 2 * c := by
    change q (j (p,L u)) < ρ ^ 2 * c
    rw [hrec]
    exact hsmall
  have hnorm := belowRadius (fun v => Q (p,v)) ρ c hρ hc
    (hunit p hpv) hhom (L u) hbound
  have hmem := hball p hpu (L u) hnorm
  rw [hrec] at hmem
  exact hmem

-- Keep the choice of q outside the choice of chart and inverse.
-- Every threshold is for the same fixed source and forward map.
set_option maxHeartbeats 600000 in
private theorem compactSublevels :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞),
    range z ⊆ T.source →
    (∀ x ∈ T.source, T.symm (F x) = x) →
      ∀ q : NormalTotal d → ℝ, Continuous q →
        (∀ p (u : CompletedNormalFiber d p), u ≠ 0 → 0 < q ⟨p,u⟩) →
        (∀ p (u : CompletedNormalFiber d p) (t : ℝ),
          q ⟨p,t • u⟩ = t ^ 2 * q ⟨p,u⟩) →
        (∀ C : Set (Completion.Surface d), IsCompact C →
          ∃ ε : ℝ, 0 < ε ∧ ∀ x : NormalTotal d, x.proj ∈ C → q x < ε →
            x ∈ T.source ∧ T.symm (F x) = x) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : NormalTotal d,
          x.proj ∈ range (Completion.surfaceCore d) → q x < ε →
            x ∈ T.source ∧ T.symm (F x) = x := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro F T hz hleft q hq hpos hscale
  have hzero : ∀ p, (⟨p,0⟩ : NormalTotal d) ∈ T.source :=
    fun p => hz ⟨p,rfl⟩
  have hlocal := localSublevel d T.source T.open_source hzero q hq hpos hscale
  have hcompact : ∀ C : Set (Completion.Surface d), IsCompact C →
      ∃ ε : ℝ, 0 < ε ∧ ∀ x : NormalTotal d, x.proj ∈ C → q x < ε →
        x ∈ T.source ∧ T.symm (F x) = x := by
    intro C hc
    obtain ⟨ε,hε,hs⟩ := commonThreshold (fun x : NormalTotal d => x.proj)
      q T.source hlocal C hc
    refine ⟨ε, hε, ?_⟩
    intro x hx hsmall
    have hmem := hs x hx hsmall
    exact ⟨hmem, hleft x hmem⟩
  exact ⟨hcompact, hcompact _ (compactCore d).1⟩

-- A single inverse works for the full open end disks and for a
-- sufficiently small quadratic sublevel over each compact set.
set_option maxHeartbeats 600000 in
theorem tubular_inverse_has_uniform_quadratic_sublevels_on_compact_sets :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let τ : Completion.Surface d → ℝ := normalCutoff d
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  ∃ F : NormalTotal d → Completion.Ambient d,
    (∀ p, F (z p) = Completion.surfaceMap d p) ∧
    (∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt J (𝓡 4) ∞ F x) ∧
    (∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
      fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 =
        ContinuousLinearMap.id ℝ (Model 2)) ∧
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d),
      τ (seamSurface d e t) = 1 → ∀ v : Model 2,
      F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ = seamDiskMap d e t v) ∧
    (∃ U : Set (Completion.Surface d),
      IsOpen U ∧ closedEnds d ⊆ U ∧ U ⊆ seamDomain d ∧
      (∀ p ∈ U, τ p = 1) ∧
      ∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
        ∀ v : Model 2, F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
          seamDiskMap d e t v) ∧
    (∀ p, IsLocalDiffeomorphAt J (𝓡 4) ∞ F (z p)) ∧
    ∃ T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞,
      range z ⊆ T.source ∧
      EqOn T F T.source ∧
      T.target = F '' T.source ∧
      range (Completion.surfaceMap d) ⊆ T.target ∧
      (∀ p, T.symm (Completion.surfaceMap d p) = z p) ∧
      (∀ x ∈ T.source, T.symm (F x) = x) ∧
      (∀ y ∈ T.target, F (T.symm y) = y) ∧
      (∀ x ∈ T.source, ∀ p, F x = Completion.surfaceMap d p ↔ x = z p) ∧
      ContMDiffOn (𝓡 4) (𝓡 2) ∞ (projBase ∘ T.symm) T.target ∧
      (∀ p, (projBase ∘ T.symm) (Completion.surfaceMap d p) = p) ∧
      (∀ x ∈ T.source, (projBase ∘ T.symm) (F x) = projBase x) ∧
      (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
        ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
        let t := (p.1, positiveToSeam d p.2)
        let x : NormalTotal d := ⟨seamSurface d e t, seamNormalFrame d e t v⟩
        x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
          T.symm (endDiskMap d e p v) = x ∧
          (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p) ∧
      ∀ q : NormalTotal d → ℝ, Continuous q →
        (∀ p (u : CompletedNormalFiber d p), u ≠ 0 → 0 < q ⟨p,u⟩) →
        (∀ p (u : CompletedNormalFiber d p) (t : ℝ),
          q ⟨p,t • u⟩ = t ^ 2 * q ⟨p,u⟩) →
        (∀ C : Set (Completion.Surface d), IsCompact C →
          ∃ ε : ℝ, 0 < ε ∧ ∀ x : NormalTotal d, x.proj ∈ C → q x < ε →
            x ∈ T.source ∧ T.symm (F x) = x) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : NormalTotal d,
          x.proj ∈ range (Completion.surfaceCore d) → q x < ε →
            x ∈ T.source ∧ T.symm (F x) = x := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  obtain ⟨F, haxis, hnear, hnormal, hfixed, hU, hlocal, T, hz, heq,
      htarget, himage, hinv, hleft, hright, hpre, hsmooth, hbase, hrecover, hdisks⟩ :=
    tubular_inverse_reads_both_full_open_end_disks d
  exact ⟨F, haxis, hnear, hnormal, hfixed, hU, hlocal, T, hz, heq,
    htarget, himage, hinv, hleft, hright, hpre, hsmooth, hbase, hrecover, hdisks,
    compactSublevels d F T hz hleft⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let τ : Completion.Surface d → ℝ := normalCutoff d
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  ∃ F : NormalTotal d → Completion.Ambient d,
    (∀ p, F (z p) = Completion.surfaceMap d p) ∧
    (∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt J (𝓡 4) ∞ F x) ∧
    (∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
      fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 =
        ContinuousLinearMap.id ℝ (Model 2)) ∧
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d),
      τ (seamSurface d e t) = 1 → ∀ v : Model 2,
      F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ = seamDiskMap d e t v) ∧
    (∃ U : Set (Completion.Surface d),
      IsOpen U ∧ closedEnds d ⊆ U ∧ U ⊆ seamDomain d ∧
      (∀ p ∈ U, τ p = 1) ∧
      ∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
        ∀ v : Model 2, F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
          seamDiskMap d e t v) ∧
    (∀ p, IsLocalDiffeomorphAt J (𝓡 4) ∞ F (z p)) ∧
    ∃ T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞,
      range z ⊆ T.source ∧
      EqOn T F T.source ∧
      T.target = F '' T.source ∧
      range (Completion.surfaceMap d) ⊆ T.target ∧
      (∀ p, T.symm (Completion.surfaceMap d p) = z p) ∧
      (∀ x ∈ T.source, T.symm (F x) = x) ∧
      (∀ y ∈ T.target, F (T.symm y) = y) ∧
      (∀ x ∈ T.source, ∀ p, F x = Completion.surfaceMap d p ↔ x = z p) ∧
      ContMDiffOn (𝓡 4) (𝓡 2) ∞ (projBase ∘ T.symm) T.target ∧
      (∀ p, (projBase ∘ T.symm) (Completion.surfaceMap d p) = p) ∧
      (∀ x ∈ T.source, (projBase ∘ T.symm) (F x) = projBase x) ∧
      (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
        ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
        let t := (p.1, positiveToSeam d p.2)
        let x : NormalTotal d := ⟨seamSurface d e t, seamNormalFrame d e t v⟩
        x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
          T.symm (endDiskMap d e p v) = x ∧
          (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p) ∧
      ∀ q : NormalTotal d → ℝ, Continuous q →
        (∀ p (u : CompletedNormalFiber d p), u ≠ 0 → 0 < q ⟨p,u⟩) →
        (∀ p (u : CompletedNormalFiber d p) (t : ℝ),
          q ⟨p,t • u⟩ = t ^ 2 * q ⟨p,u⟩) →
        (∀ C : Set (Completion.Surface d), IsCompact C →
          ∃ ε : ℝ, 0 < ε ∧ ∀ x : NormalTotal d, x.proj ∈ C → q x < ε →
            x ∈ T.source ∧ T.symm (F x) = x) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : NormalTotal d,
          x.proj ∈ range (Completion.surfaceCore d) → q x < ε →
            x ∈ T.source ∧ T.symm (F x) = x := tubular_inverse_has_uniform_quadratic_sublevels_on_compact_sets

end KnotHolonomy.ProofExecution20261113.OriginalTubularInverseHasUniformQuadraticSublevelsOnCompactSets
