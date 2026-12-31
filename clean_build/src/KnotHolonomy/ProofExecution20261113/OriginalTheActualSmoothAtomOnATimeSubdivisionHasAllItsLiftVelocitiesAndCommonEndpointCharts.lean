import KnotHolonomy.ProofExecution20261113.OriginalEachTimeCoverOfAParameterizedPathHasOneBufferedSubdivisionAndSmoothRescalings
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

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
open scoped Classical
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open OriginalEachTimeCoverOfAParameterizedPathHasOneBufferedSubdivisionAndSmoothRescalings
set_option maxHeartbeats 159000000
set_option maxRecDepth 63000
set_option synthInstance.maxHeartbeats 1800000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualSmoothAtomOnATimeSubdivisionHasAllItsLiftVelocitiesAndCommonEndpointCharts

universe u

/-- Restrict the parameter domain at both ends of the path. Only the
two endpoint maps need to land in the prescribed open set here. -/
private theorem endpointDomain
    {Y : Type*} [TopologicalSpace Y]
    (a : Model 4) (D A : Set (Model 4)) (z : Model 4 → Model 4)
    (V : Set Y) (γ : Model 4 → ℝ → Y)
    (hD : IsOpen D) (ha : a ∈ D) (hA : IsOpen A)
    (hz : ContinuousOn z D) (hza : z a ∈ A)
    (hV : IsOpen V) (hzero : γ a 0 ∈ V) (hone : γ a 1 ∈ V)
    (hγ : ∀ r ∈ Icc (0 : ℝ) 1,
      ContinuousOn (fun x => γ x r) (D ∩ z ⁻¹' A)) :
    ∃ B : Set (Model 4), IsOpen B ∧ a ∈ B ∧ B ⊆ D ∧
      MapsTo z B A ∧ ∀ x ∈ B, γ x 0 ∈ V ∧ γ x 1 ∈ V := by
  let C := D ∩ z ⁻¹' A
  have hC : IsOpen C := hz.isOpen_inter_preimage hD hA
  have haC : a ∈ C := ⟨ha, hza⟩
  let left := fun x => γ x 0
  let right := fun x => γ x 1
  have hl : ContinuousOn left C := hγ 0 ⟨le_rfl, zero_le_one⟩
  have hr : ContinuousOn right C := hγ 1 ⟨zero_le_one, le_rfl⟩
  let L := C ∩ left ⁻¹' V
  let R := C ∩ right ⁻¹' V
  have hL : IsOpen L := hl.isOpen_inter_preimage hC hV
  have hR : IsOpen R := hr.isOpen_inter_preimage hC hV
  have haL : a ∈ L := ⟨haC, hzero⟩
  have haR : a ∈ R := ⟨haC, hone⟩
  refine ⟨L ∩ R, hL.inter hR, ⟨haL, haR⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact hx.1.1.1
  · intro x hx
    exact hx.1.1.2
  · intro x hx
    exact ⟨hx.1.2, hx.2.2⟩

/-- Pull the time domain back through the parameter change before
restricting to any of the readings. This keeps all differentiability
claims inside the open domain of the change of parameters. -/
private theorem parameterTimeDomain
    (B : Set (Model 4)) (z : Model 4 → Model 4)
    (T : Set (Model 4 × ℝ)) (hB : IsOpen B)
    (hz : ContDiffOn ℝ ∞ z B) (hT : IsOpen T) :
    let F := fun y : Model 4 × ℝ => (z y.1, y.2)
    let A := (B ×ˢ (univ : Set ℝ)) ∩ F ⁻¹' T
    IsOpen A ∧ ContDiffOn ℝ ∞ F A ∧ MapsTo F A T := by
  intro F A
  let C := B ×ˢ (univ : Set ℝ)
  have hC : IsOpen C := hB.prod isOpen_univ
  have hfst : ContDiffOn ℝ ∞ (fun y : Model 4 × ℝ => y.1) C :=
    contDiff_fst.contDiffOn
  have hsnd : ContDiffOn ℝ ∞ (fun y : Model 4 × ℝ => y.2) C :=
    contDiff_snd.contDiffOn
  have hmap : MapsTo (fun y : Model 4 × ℝ => y.1) C B := by
    intro y hy
    exact hy.1
  have hzfst : ContDiffOn ℝ ∞ (fun y : Model 4 × ℝ => z y.1) C :=
    hz.comp hfst hmap
  have hF : ContDiffOn ℝ ∞ F C := hzfst.prodMk hsnd
  have hopen : IsOpen A :=
    hF.continuousOn.isOpen_inter_preimage hC hT
  have hsub : A ⊆ C := fun _ hy => hy.1
  exact ⟨hopen, hF.mono hsub, fun _ hy => hy.2⟩

/-- Compute the derivative along the actual time line in a reading.
The rescaling factor is already accounted for by the derivative of F. -/
private theorem smoothReadingVelocity
    (F : Model 4 × ℝ → Model 4) (A : Set (Model 4 × ℝ))
    (hA : IsOpen A) (hF : ContDiffOn ℝ ∞ F A) :
    let v := fun y => fderiv ℝ F y (0,1)
    ContDiffOn ℝ ∞ v A ∧
      ∀ y ∈ A, HasDerivAt (fun r => F (y.1,r)) (v y) y.2 := by
  intro v
  let e : Model 4 × ℝ := (0, 1)
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ F) A :=
    hF.fderiv_of_isOpen hA (by simp)
  have he : ContDiffOn ℝ ∞ (fun _ : Model 4 × ℝ => e) A :=
    contDiff_const.contDiffOn
  have hv : ContDiffOn ℝ ∞ v A := hdf.clm_apply he
  refine ⟨hv, ?_⟩
  intro y hy
  have hat : ContDiffAt ℝ ∞ F y := hF.contDiffAt (hA.mem_nhds hy)
  let L : ℝ → Model 4 × ℝ := fun r => (y.1, r)
  have hL : HasDerivAt L e y.2 :=
    (hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id' y.2)
  have hD : HasFDerivAt F (fderiv ℝ F y) (L y.2) :=
    (hat.differentiableAt (by simp)).hasFDerivAt
  exact hD.comp_hasDerivAt y.2 hL

theorem the_original_atom_has_one_buffered_partition_with_smooth_lifts_and_velocities_near_each_supported_parameter :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (J : Type u) (U : J → Set (P S)) (H : J → P S → Model 4),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let I₀ := Icc (0 : ℝ) 1
    let c := extChartAt (𝓡 4) X.baseChart
    (∀ j, IsOpen (U j)) →
    (∀ j, ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ (H j) (U j)) →
    (∀ p ∈ originalWholeLoopImage S X, ∃ j, p ∈ U j) →
    ∀ p ∈ tsupport X.ζ, ∀ k : Fin X.arity,
    ∀ (a : Model 4) (D : Set (Model 4)) (z : Model 4 → Model 4) (V₀ : Set (P S)),
      IsOpen D → a ∈ D → ContDiffOn ℝ ∞ z D → z a = c p → IsOpen V₀ → p ∈ V₀ →
      let γ := fun (x : Model 4) (s : ℝ) => X.Q k (z x, s)
      ∃ (N : ℕ) (t : ℕ → ℝ) (i : ℕ → J) (d : ℝ) (Z : ℕ → Set (Model 4 × ℝ)),
        let s := fun (j : ℕ) (r : ℝ) => t j + r * (t (j+1) - t j)
        let q := fun (j : ℕ) (y : Model 4 × ℝ) => γ y.1 (s j y.2)
        let h := fun j => H (i j) ∘ q j
        let v := fun j y => fderiv ℝ (h j) y (0,1)
        let K := Metric.closedBall a (2*d)
        0 < d ∧ K ⊆ D ∧ MapsTo z K X.parameterOpen ∧
        t 0 = 0 ∧ t (N+1) = 1 ∧ Monotone t ∧ (∀ j, t j ∈ I₀) ∧
        (∀ j ≤ N, 0 ≤ t (j+1) - t j ∧ t (j+1) - t j ≤ 1 ∧
          s j 0 = t j ∧ s j 1 = t (j+1) ∧ MapsTo (s j) I₀ I₀ ∧
          (∀ r, HasDerivAt (s j) (t (j+1) - t j) r) ∧
          IsOpen (Z j) ∧ K ×ˢ I₀ ⊆ Z j ∧
          (∀ y ∈ Z j, (z y.1, s j y.2) ∈ X.parameterTimeOpen) ∧
          ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ (q j) (Z j) ∧
          MapsTo (q j) (Z j) (U (i j)) ∧
          ContDiffOn ℝ ∞ (h j) (Z j) ∧ ContDiffOn ℝ ∞ (v j) (Z j) ∧
          ∀ y ∈ Z j, HasDerivAt (fun r => h j (y.1,r)) (v j y) y.2) ∧
        (∀ j < N, ∀ x ∈ K, γ x (t (j+1)) ∈ U (i j) ∩ U (i (j+1))) ∧
        (∀ x ∈ K, γ x 0 ∈ U (i 0) ∩ V₀ ∧ γ x 1 ∈ U (i N) ∩ V₀) ∧
        (∀ x ∈ K, ∀ b ∈ tsupport X.ζ, z x = c b → γ x 0 = b ∧ γ x 1 = b) ∧
        ∀ x ∈ Metric.closedBall a d, ∀ w : Model 4, ‖w‖ ≤ d → x+w ∈ K := by
  intro Knot disk ν omega S X J U H I₀ c
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro hU hH hcover p hp k a D z V₀ hD ha hz hza hV hpV γ
  have hpa : z a ∈ X.parameterOpen := by
    rw [hza]
    exact (X.support_reads p hp).2
  have hbase (x : Model 4) (b : P S) (hb : b ∈ tsupport X.ζ)
      (hxb : z x = c b) : γ x 0 = b ∧ γ x 1 = b := by
    change X.Q k (z x, 0) = b ∧ X.Q k (z x, 1) = b
    rw [hxb]
    exact X.commonBase b hb k
  have hcenter := hbase a p hp hza
  have hzero : γ a 0 ∈ V₀ := hcenter.1.symm ▸ hpV
  have hone : γ a 1 ∈ V₀ := hcenter.2.symm ▸ hpV
  have hslice : ∀ r ∈ I₀,
      ContinuousOn (fun x => γ x r) (D ∩ z ⁻¹' X.parameterOpen) := by
    intro r hr
    let C := D ∩ z ⁻¹' X.parameterOpen
    let L := fun x => (z x, r)
    have hsub : C ⊆ D := fun _ hx => hx.1
    have hL : ContinuousOn L C :=
      (hz.continuousOn.mono hsub).prodMk continuousOn_const
    have hLt : MapsTo L C X.parameterTimeOpen := by
      intro x hx
      exact X.time_covers_core ⟨hx.2, hr⟩
    exact (X.smoothQ k).continuousOn.comp hL hLt
  obtain ⟨B, hB, haB, hBD, hzB, hends⟩ :=
    endpointDomain a D X.parameterOpen z V₀ γ hD ha X.parameter_isOpen
      hz.continuousOn hpa hV hzero hone hslice

  -- The open sets W retain both the time-domain and the reading conditions.
  let F := fun y : Model 4 × ℝ => (z y.1, y.2)
  let A := (B ×ˢ (univ : Set ℝ)) ∩ F ⁻¹' X.parameterTimeOpen
  have hdomain : IsOpen A ∧ ContDiffOn ℝ ∞ F A ∧ MapsTo F A X.parameterTimeOpen :=
    parameterTimeDomain B z X.parameterTimeOpen hB (hz.mono hBD) X.time_isOpen
  let G := X.Q k ∘ F
  have hG : ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ G A :=
    (X.smoothQ k).comp hdomain.2.1.contMDiffOn hdomain.2.2
  let W := fun j => A ∩ G ⁻¹' U j
  have hW : ∀ j, IsOpen (W j) := fun j =>
    hG.continuousOn.isOpen_inter_preimage hdomain.1 (hU j)
  have hcoverW : ∀ r ∈ I₀, ∃ j, (a,r) ∈ W j := by
    intro r hr
    have htime : (z a,r) ∈ X.parameterTimeOpen :=
      X.time_covers_core ⟨hpa, hr⟩
    have haA : (a,r) ∈ A := ⟨⟨haB, mem_univ r⟩, htime⟩
    have himage : G (a,r) ∈ originalWholeLoopImage S X := by
      change X.Q k (z a, r) ∈ originalWholeLoopImage S X
      rw [hza]
      apply mem_iUnion.mpr
      refine ⟨k, ?_⟩
      exact ⟨(p, r), ⟨hp, hr⟩, rfl⟩
    obtain ⟨j, hj⟩ := hcover _ himage
    exact ⟨j, haA, hj⟩
  obtain ⟨N, t, i, d, hd, hKB, ht0, ht1, hm, ht, hpieces, hjoint, hend, hbuf⟩ :=
    one_parameter_ball_serves_all_pieces_of_the_same_time_partition_and_their_common_endpoints
      a B W hB haB hW hcoverW

  let K := Metric.closedBall a (2*d)
  let s := fun (j : ℕ) (r : ℝ) => t j + r * (t (j+1) - t j)
  let R := fun (j : ℕ) (y : Model 4 × ℝ) => (y.1, s j y.2)
  let Z := fun j => (R j) ⁻¹' W (i j)
  let q := fun (j : ℕ) (y : Model 4 × ℝ) => γ y.1 (s j y.2)
  let h := fun j => H (i j) ∘ q j
  have hKD : K ⊆ D := hKB.trans hBD
  have hzK : MapsTo z K X.parameterOpen := by
    intro x hx
    exact hzB (hKB hx)
  refine ⟨N, t, i, d, Z, hd, hKD, hzK, ht0, ht1, hm, ht,
    ?_, ?_, ?_, ?_, hbuf⟩
  · intro j hj
    obtain ⟨hl, hu, hs0, hs1, hs, hdj, hR, hopen, hstrip⟩ := hpieces j hj
    have hRA : MapsTo (R j) (Z j) A := by
      intro y hy
      exact hy.1
    have htime : ∀ y ∈ Z j, (z y.1, s j y.2) ∈ X.parameterTimeOpen := by
      intro y hy
      exact hdomain.2.2 (hRA hy)
    have hrescale : ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) 𝓘(ℝ, Model 4 × ℝ) ∞
        (R j) (Z j) :=
      hR.contDiffOn.contMDiffOn
    have hq : ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ (q j) (Z j) :=
      hG.comp hrescale hRA
    have hqU : MapsTo (q j) (Z j) (U (i j)) := by
      intro y hy
      exact hy.2
    have hh : ContDiffOn ℝ ∞ (h j) (Z j) :=
      ((hH (i j)).comp hq hqU).contDiffOn
    obtain ⟨hv, hder⟩ := smoothReadingVelocity (h j) (Z j) hopen hh
    exact ⟨hl, hu, hs0, hs1, hs, hdj, hopen, hstrip, htime,
      hq, hqU, hh, hv, hder⟩
  · intro j hj x hx
    have hboth := hjoint j hj x hx
    exact ⟨hboth.1.2, hboth.2.2⟩
  · intro x hx
    have hu := hend x hx
    have hv := hends x (hKB hx)
    exact ⟨⟨hu.1.2, hv.1⟩, ⟨hu.2.2, hv.2⟩⟩
  · intro x _ b hb heq
    exact hbase x b hb heq

end KnotHolonomy.ProofExecution20261113.OriginalTheActualSmoothAtomOnATimeSubdivisionHasAllItsLiftVelocitiesAndCommonEndpointCharts
