import KnotHolonomy.ProofExecution20261113.OriginalAnActualGaugeScoreMissesAnySufficientlySparseCell
import KnotHolonomy.Family.KnotComplementPathConnected

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option synthInstance.maxHeartbeats 6700000
set_option maxHeartbeats 1510000000
set_option synthInstance.maxSize 8100

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open ASDWeightedGauge CovariantSobolev
open private gauge from
  KnotHolonomy.ProofExecution20261113.OriginalTheFiveOddProductsRecoverAllFourGaugeJetLimits
open private unit0 from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualReferenceCutFollowsFromTwoUnnormalizedBands
open private SmoothReferenceCut from
  KnotHolonomy.ProofExecution20261113.OriginalOneSmoothReferenceCutGivesActualCauchyRelabelling
open private altitude altitude_continuous highEnd highEnd_open highEnd_spec strip
  CentralStrip physical_strip_measure from
  KnotHolonomy.ProofExecution20261113.OriginalOneLateCentralStripProducesBothActualLinearStaircases
open private same_smoothed_time_native smoothed_native_time_is_parallel_where_high
  timeProfile timeProfile_eq_time timeProfile_eq_zero timeProfile_le_of_nonneg derivative_bound_between_plateaus from
  KnotHolonomy.ProofExecution20261113.OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports
open private score one_small_cell one_late_tail rescale rescale_smooth rescale_bound from
  KnotHolonomy.ProofExecution20261113.OriginalAnActualGaugeScoreMissesAnySufficientlySparseCell
open scoped NNReal InnerProductSpace
open PhysicalTangentMetric.PhysicalTangent

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryActualGaugeSuppliesItsOwnCommonSignedStrip

universe u

private def lamp (x : ℝ) : ℝ := Real.smoothTransition x * Real.smoothTransition (3-x)

private theorem lamp_smooth : ContDiff ℝ ∞ lamp :=
  Real.smoothTransition.contDiff.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub contDiff_id))

private theorem lamp_norm (x : ℝ) : ‖lamp x‖ ≤ 1 := by
  have h : 0 ≤ lamp x := mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _)
  rw [Real.norm_of_nonneg h]
  exact (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

private theorem lamp_out {x : ℝ} (hx : x ∉ Icc (0:ℝ) 3) : lamp x = 0 := by
  unfold lamp
  by_cases h : x < 0
  · rw [Real.smoothTransition.zero_of_nonpos h.le,zero_mul]
  have hu : 3 < x := lt_of_not_ge (fun l => hx ⟨le_of_not_gt h,l⟩)
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu.le),mul_zero]

private theorem lamp_one {x : ℝ} (hx : x ∈ Icc (1:ℝ) 2) : lamp x = 1 := by
  unfold lamp
  rw [Real.smoothTransition.one_of_one_le hx.1,
    Real.smoothTransition.one_of_one_le (by linarith [hx.2] : 1 ≤ 3-x),one_mul]

private theorem lamp_slope : ∃ B : ℝ, 1 ≤ B ∧ ∀ t, ‖deriv lamp t‖ ≤ B := by
  simpa only [iteratedDeriv_one] using derivative_bound_between_plateaus lamp_smooth
    0 3 0 0 (fun _ ht => lamp_out (fun h => ht.not_ge h.1))
    (fun _ ht => lamp_out (fun h => ht.not_ge h.2)) 1

section Metric

variable {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P] [IsManifold (𝓡 4) ∞ P]

omit [IsManifold (𝓡 4) ∞ P] in
private theorem bound_from_unit (g : SmoothMetric (n := 4) P) (q : P)
    (D : TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (hD : ∀ v, g.tensor q v v ≤ 1 → ‖D v‖ ≤ 1) (v : TangentSpace (𝓡 4) q) :
    ‖D v‖ ≤ Real.sqrt (g.tensor q v v) := by
  let t := toNative g q
  let x := t.symm v
  have hnorm : Real.sqrt (g.tensor q v v) = ‖x‖ := by
    have he := norm_sq_eq_g g q x
    change ‖x‖^2 = g.tensor q (t x) (t x) at he
    rw [show t x = v from t.apply_symm_apply _] at he
    rw [← he,Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm]
  by_cases h : x = 0
  · have hv : v = 0 := (t.apply_symm_apply v).symm.trans (by change t x = 0; rw [h,map_zero])
    rw [hv,map_zero,norm_zero]
    exact norm_nonneg _
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have htu : g.tensor q (t u) (t u) ≤ 1 := by
    have he := norm_sq_eq_g g q u
    rw [hu,one_pow] at he
    exact he.symm.le
  have hx : ‖x‖ • t u = v := by
    rw [← map_smul,show ‖x‖ • u = x from smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _]
    exact t.apply_symm_apply _
  calc
    _ = ‖D (‖x‖ • t u)‖ := by rw [hx]
    _ = ‖x‖ * ‖D (t u)‖ := by rw [map_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
    _ ≤ ‖x‖ := mul_le_of_le_one_right (norm_nonneg _) (hD _ htu)

omit [IsManifold (𝓡 4) ∞ P] in
private theorem scaled_product_derivative (A : ℝ) (hA : 0 ≤ A) (f g : P → ℝ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ g)
    (q : P) (v : TangentSpace (𝓡 4) q) (hF : ‖f q‖ ≤ 1) (hG : ‖g q‖ ≤ 1) :
    ‖mvfderiv (𝓡 4) (fun p => A * (f p * g p)) q v‖ ≤
      A * (‖mvfderiv (𝓡 4) g q v‖ + ‖mvfderiv (𝓡 4) f q v‖) := by
  have h₀ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun _ : P => A) := contMDiff_const
  have h₁ := (hf q).mdifferentiableAt (by simp)
  have h₂ := (hg q).mdifferentiableAt (by simp)
  have hfg : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) (fun p => f p * g p) q := h₁.mul h₂
  rw [mvfderiv_fun_mul ((h₀ q).mdifferentiableAt (by simp)) hfg,
    mvfderiv_const,mvfderiv_fun_mul h₁ h₂]
  simp only [smul_zero,add_zero,_root_.smul_apply,_root_.add_apply,
    smul_eq_mul,norm_mul,Real.norm_of_nonneg hA]
  apply mul_le_mul_of_nonneg_left _ hA
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hF)
    (mul_le_of_le_one_left (norm_nonneg _) hG)

end Metric

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega)

private abbrev smoothTime (q : ASDGeometry.Complement S.completion) := timeProfile (altitude S q)

private theorem late_support {N L : ℝ} (hN : 4 ≤ N) (hL : 1 ≤ L)
    (q : ASDGeometry.Complement S.completion)
    (hq : (rescale lamp L⁻¹ N ∘ smoothTime S) q ≠ 0) : q ∈ strip S N (3*L) := by
  have hl : 0 < L := by linarith
  have hp : L⁻¹ * (smoothTime S q - N) ∈ Icc (0 : ℝ) 3 :=
    Classical.byContradiction fun h => hq (lamp_out h)
  have hhi : N ≤ smoothTime S q := by
    have h := (le_inv_mul_iff₀ hl).mp hp.1
    linarith
  have hn : 1 < altitude S q := by
    by_contra! h
    unfold smoothTime at hhi
    rw [timeProfile_eq_zero h] at hhi
    linarith
  have he : smoothTime S q ≤ altitude S q := timeProfile_le_of_nonneg (by linarith)
  have hqt := hhi.trans he
  have eq : smoothTime S q = altitude S q := timeProfile_eq_time (by linarith)
  refine ⟨hqt,?_⟩
  have hh := (inv_mul_le_iff₀ hl).mp hp.2
  rw [eq] at hh
  linarith

private theorem late_plateau {N L : ℝ} (hN : 4 ≤ N) (hL : 1 ≤ L)
    (q : ASDGeometry.Complement S.completion)
    (hq : altitude S q ∈ Icc (N+L) (N+L+L)) :
    (rescale lamp L⁻¹ N ∘ smoothTime S) q = 1 := by
  have hl : 0 < L := by linarith
  have he : smoothTime S q = altitude S q := timeProfile_eq_time (by linarith [hq.1])
  change lamp (L⁻¹ * (smoothTime S q - N)) = 1
  rw [he]
  exact lamp_one ⟨(le_inv_mul_iff₀ hl).mpr (by linarith [hq.1]),
    (inv_mul_le_iff₀ hl).mpr (by linarith [hq.2])⟩

private theorem late_time_derivative (q : ASDGeometry.Complement S.completion)
    (hG : S.GeometryConditions) (h : 4 ≤ altitude S q) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ v : TangentSpace (𝓡 4) q,
      ‖mvfderiv (𝓡 4) (smoothTime S) q v‖ ≤ Real.sqrt (S.metricData.metric.tensor q v v) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  change 4 ≤ actualCompletedHeight disk q.val at h
  exact bound_from_unit S.metricData.metric q (mvfderiv (𝓡 4) (smoothTime S) q)
    (smoothed_native_time_is_parallel_where_high S hG q (by linarith)).2

namespace ScoreCell

private def left (m : ℕ) (i : Fin m) : ℝ := 1 + (i.val : ℝ) / m
private def mark (m : ℕ) (i : Fin m) := left m i + 1/(4*(m:ℝ))
private def cell (m : ℕ) (i : Fin m) := Icc (left m i) (left m i + 3/(4*(m:ℝ)))
private def test (m : ℕ) (i : Fin m) := rescale lamp (4*(m:ℝ)) (left m i)

private theorem mark_mem {m : ℕ} (hm : 0 < m) (i : Fin m) : mark m i ∈ Ioo (1:ℝ) 3 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hi : (i.val : ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast (show i.val+1 ≤ m from i.isLt)
  unfold mark left
  constructor
  · exact lt_add_of_le_of_pos (le_add_of_nonneg_right (by positivity)) (by positivity)
  · field_simp
    linarith

private theorem test_mark {m : ℕ} (hm : 0 < m) (i : Fin m) : test m i (mark m i) = 1 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have he : 4*(m:ℝ)*(mark m i-left m i) = 1 := by
    rw [mark,add_sub_cancel_left]
    field_simp
  unfold test rescale
  rw [he]
  exact lamp_one ⟨le_rfl,by norm_num⟩

private theorem test_support {m : ℕ} (hm : 0 < m) (i : Fin m) {s : ℝ}
    (h : test m i s ≠ 0) : s ∈ cell m i := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have h4 : 0 < 4*(m:ℝ) := by positivity
  have he : 4*(m:ℝ)*(s-left m i) ∈ Icc (0 : ℝ) 3 :=
    Classical.byContradiction fun hn => h (lamp_out hn)
  have hl : 0 ≤ s-left m i := nonneg_of_mul_nonneg_right he.1 h4
  have hu : s-left m i ≤ 3/(4*(m:ℝ)) := (le_div_iff₀ h4).mpr (by rw [mul_comm]; exact he.2)
  exact ⟨sub_nonneg.mp hl,by linarith⟩

private theorem disjoint {m : ℕ} (hm : 0 < m) {i j : Fin m} (hij : i ≠ j) :
    Disjoint (cell m i) (cell m j) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have lt (a b : Fin m) (h : a < b) : left m a + 3/(4*(m:ℝ)) < left m b := by
    have h' : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by
      exact_mod_cast (show a.val+1 ≤ b.val from h)
    unfold left
    field_simp
    linarith
  apply Set.disjoint_left.mpr
  intro s hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (lt i j h).not_ge (hj.1.trans hi.2)
  · exact (lt j i h).not_ge (hi.1.trans hj.2)

end ScoreCell

private def cellSet (s : ASDGeometry.Complement S.completion → ℝ) (N L : ℝ) (m : ℕ) (i : Fin m) :=
  strip S N (3*L) ∩ s ⁻¹' ScoreCell.cell m i

private theorem cell_closed {s : ASDGeometry.Complement S.completion → ℝ} (hs : Continuous s)
    (N L : ℝ) (m : ℕ) (i : Fin m) : IsClosed (cellSet S s N L m i) :=
  (isClosed_Icc.preimage (altitude_continuous S)).inter (isClosed_Icc.preimage hs)

/-- The spatial slope 4m occurs only next to h, the L⁸ gradient on the
moving tail. The time derivative has a common cost A B on the small cell. -/
private theorem cell_test_data (hG : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let r := fun (q : P) (v : TangentSpace (𝓡 4) q) => Real.sqrt (S.metricData.metric.tensor q v v)
    ∀ (s h : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ s →
      (∀ q, 0 ≤ h q) →
      (∀ q : P, ∀ v : TangentSpace (𝓡 4) q, ‖mvfderiv (𝓡 4) s q v‖ ≤ h q * r q v) →
      ∀ (N L A B : ℝ), 4 ≤ N → 1 ≤ L → 1 ≤ A → 1 ≤ B →
        (∀ t, ‖deriv lamp t‖ ≤ B) →
      ∀ m : ℕ, 0 < m → ∀ i : Fin m, ∃ f : P → ℝ,
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f ∧ (∀ p, ‖f p‖ ≤ A * B) ∧
        (∀ p, p ∉ cellSet S s N L m i → f p = 0) ∧
        (∀ p ∈ cellSet S s N L m i, ∀ v : TangentSpace (𝓡 4) p,
          ‖mvfderiv (𝓡 4) f p v‖ ≤ (A*B + A*B*(4*(m:ℝ))*h p) * r p v) ∧
        (∀ p, altitude S p ∈ Icc (N+L) (N+L+L) → s p = ScoreCell.mark m i → f p = A) := by
  classical
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro r s h hs _hh hd N L A B hN hL hA hB hder m hm i
  let u := rescale lamp L⁻¹ N ∘ smoothTime S
  let v := ScoreCell.test m i ∘ s
  have hτ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (smoothTime S) := same_smoothed_time_native G
  have hu : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ u :=
    (rescale_smooth lamp_smooth _ _).contMDiff.comp hτ
  have hv : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ v :=
    (rescale_smooth lamp_smooth _ _).contMDiff.comp hs
  have hu' (p : P) : ‖u p‖ ≤ 1 := lamp_norm _
  have hv' (p : P) : ‖v p‖ ≤ 1 := lamp_norm _
  have ha : 0 ≤ A := zero_le_one.trans hA
  have hb : 0 ≤ B := zero_le_one.trans hB
  have hl : 0 ≤ L := zero_le_one.trans hL
  refine ⟨fun p => A * (u p * v p),contMDiff_const.mul (hu.mul hv),?_,?_,?_,?_⟩
  · intro p
    rw [norm_mul,norm_mul,Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (norm_nonneg _) (hv' p)).trans ((hu' p).trans hB)) ha
  · intro p hp
    change A * (u p * v p) = 0
    by_cases he : u p = 0
    · rw [he,zero_mul,mul_zero]
    have he' : v p = 0 := by
      by_contra hn
      exact hp ⟨late_support S hN hL p he,ScoreCell.test_support hm i hn⟩
    rw [he',mul_zero,mul_zero]
  · intro p hp w
    have ht : ‖mvfderiv (𝓡 4) u p w‖ ≤ B * r p w := by
      have h₁ := rescale_bound hτ lamp_smooth hder L⁻¹ N (inv_nonneg.mpr hl) p w
      have h₂ := late_time_derivative S p hG (hN.trans hp.1.1) w
      exact h₁.trans (mul_le_mul (mul_le_of_le_one_right hb (inv_le_one_of_one_le₀ hL))
        h₂ (norm_nonneg _) hb)
    have hs' : ‖mvfderiv (𝓡 4) v p w‖ ≤ B*(4*(m:ℝ))*(h p * r p w) := by
      have h₁ := rescale_bound hs lamp_smooth hder (4*(m:ℝ)) (ScoreCell.left m i)
        (by positivity) p w
      exact h₁.trans (mul_le_mul_of_nonneg_left (hd p w) (by positivity))
    refine (scaled_product_derivative A ha u v hu hv p w (hu' p) (hv' p)).trans ?_
    exact (mul_le_mul_of_nonneg_left (add_le_add hs' ht) ha).trans_eq (by ring)
  · intro p hp he
    have hu₁ : u p = 1 := late_plateau S hN hL p hp
    have hv₁ : v p = 1 := by
      change ScoreCell.test m i (s p) = 1
      rw [he,ScoreCell.test_mark hm]
    change A * (u p * v p) = A
    rw [hu₁,hv₁,one_mul,mul_one]

/-- Both ends are tested on the very same strip. No angle, basepoint, or
chosen path in an end is used to obtain the omitted scalar value. -/
private theorem missed_value (hν : 0 < ν) (hG : S.GeometryConditions) (hM : Measured S) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    ∀ (s h : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ s → (∀ q, 0 ≤ h q) →
      MemLp h 2 S.measure → MemLp h 8 S.measure →
      (∀ q : P, ∀ v : TangentSpace (𝓡 4) q,
        ‖mvfderiv (𝓡 4) s q v‖ ≤ h q * Real.sqrt (S.metricData.metric.tensor q v v)) →
      ∀ L : ℝ, 1 ≤ L → ∀ R : ℝ, 4 ≤ R →
        ∃ Q : ℝ, R ≤ Q ∧ ∃ c ∈ Ioo (1 : ℝ) 3,
          ∀ q, altitude S q ∈ Icc Q (Q+L) → s q ≠ c := by
  classical
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro s h hs hh h₂ h₈ hd L hL R hR
  let μ := S.measure
  obtain ⟨A,hA,hε⟩ := (OriginalAnActualGaugeScoreMissesAnySufficientlySparseCell.sparse_score_control S hG hM).2
  obtain ⟨B,hB,hder⟩ := lamp_slope
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hb' : 0 < B := zero_lt_one.trans_le hB
  have hl : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨ε,he,hexclude⟩ := hε (A*B) (by positivity)
  obtain ⟨V,hV,hvol⟩ := physical_strip_measure S hν hG
  obtain ⟨m,hm⟩ := exists_nat_gt (V * (3*L) / ε)
  have hm₀ : 0 < m := by
    have hp : 0 < (m:ℝ) := lt_of_le_of_lt (by positivity) hm
    exact_mod_cast hp
  let D := A * B * (4*(m:ℝ))
  let b := fun p => D * h p
  have hb (p : P) : 0 ≤ b p := mul_nonneg (by unfold D; positivity) (hh p)
  have hb₂ : MemLp b 2 μ := h₂.const_mul D
  have hb₈ : MemLp b 8 μ := h₈.const_mul D
  obtain ⟨N,hN,hsmall⟩ := one_late_tail μ (altitude S) (altitude_continuous S).measurable b hb₈ R
  have hn := hR.trans hN
  let Z := cellSet S s N L m
  let W := strip S N (3*L)
  have hclosed (i : Fin m) : IsClosed (Z i) := cell_closed S hs.continuous N L m i
  have hsub (i : Fin m) : Z i ⊆ W := inter_subset_left
  have hdis {i j : Fin m} (hij : i ≠ j) : Disjoint (Z i) (Z j) := by
    apply Set.disjoint_left.mpr
    intro p hi hj
    exact Set.disjoint_left.mp (ScoreCell.disjoint hm₀ hij) hi.2 hj.2
  obtain ⟨_,hfin,hsize⟩ := hvol N (3*L) (by linarith) (by linarith)
  have hmass : μ.real W < (m:ℝ) * ε := hsize.trans_lt ((div_lt_iff₀ he).mp hm)
  obtain ⟨i,hi⟩ := one_small_cell μ Z W (fun i => (hclosed i).measurableSet)
    hsub (fun ⦃i j⦄ hij => @hdis i j hij) hfin ε hmass
  have htail : eLpNorm ((Z i).indicator b) 8 μ ≤ 1/2 :=
    hsmall (Z i) (hclosed i).measurableSet (fun _ hp => hp.1.1)
  obtain ⟨f,hf,hbound,hzero,hgrad,hmark⟩ := cell_test_data S hG s h hs hh hd
    N L A B hn hL hA hB hder m hm₀ i
  have hmiss := hexclude (Z i) f b (hclosed i) hi hf hbound hzero hb hb₂ hb₈ htail hgrad
  exact ⟨N+L,by linarith,ScoreCell.mark m i,ScoreCell.mark_mem hm₀ i,
    fun p hp heq => hmiss p (hmark p hp heq)⟩

/-- A missing value separates the score on each cylinder. The only use of
the end topology is connectedness of the actual knot complement. -/
private theorem one_side_of_missed_value (hG : S.GeometryConditions)
    (s : ASDGeometry.Complement S.completion → ℝ) (hs : Continuous s)
    {N L c : ℝ} (hN : 1 < N) (hc : c ∈ Ioo (1:ℝ) 3)
    (hmiss : ∀ p, altitude S p ∈ Icc N (N+L) → s p ≠ c) (e : Bool) :
    (∀ q ∈ highEnd S e, altitude S q ∈ Icc N (N+L) → s q ≤ 3) ∨
    (∀ q ∈ highEnd S e, altitude S q ∈ Icc N (N+L) → 1 ≤ s q) := by
  classical
  let P := ASDGeometry.Complement S.completion
  let E := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e)
  let _ : PathConnectedSpace E :=
    KnotHolonomy.Family.KnotComplementPathConnected.complement_pathConnected (ASDGeometry.endKnot (K := K) e)
  let T := ↥(Icc N (N+L))
  let T' := ↥(Ioi (1 : ℝ))
  let _ : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨cyl,_,htime,_,_,_,_⟩ :=
    OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime.the_same_original_end_product_measure_reads_its_actual_restricted_real_time.{u,0}
      S hG (highEnd S) (fun _ => altitude S) (highEnd_open S) (highEnd_spec S)
      (fun e z _ _ => actualCompletedHeight_openEnd disk e z)
  let t : T → T' := fun v => ⟨v.val,hN.trans_le v.property.1⟩
  have ht : Continuous t := continuous_subtype_val.subtype_mk _
  let F : E × T → P := fun z => (cyl e (z.1,t z.2)).val
  have hF : Continuous F := continuous_subtype_val.comp
    ((cyl e).continuous.comp (continuous_fst.prodMk (ht.comp continuous_snd)))
  have hf (z : E × T) : altitude S (F z) ∈ Icc N (N+L) := by
    change altitude S (cyl e (z.1,t z.2)).val ∈ _
    rw [htime e (z.1,t z.2)]
    exact z.2.property
  have cover (q : P) (hq : q ∈ highEnd S e) (h : altitude S q ∈ Icc N (N+L)) :
      ∃ z : E × T, F z = q := by
    let p := (⟨q,hq⟩ : highEnd S e)
    let u := (cyl e).symm p
    have he : (cyl e u).val = q := congrArg Subtype.val ((cyl e).apply_symm_apply p)
    have hv : u.2.val ∈ Icc N (N+L) := by
      rw [← htime e u,he]
      exact h
    exact ⟨(u.1,⟨u.2.val,hv⟩),he⟩
  by_cases h : ∀ q ∈ highEnd S e, altitude S q ∈ Icc N (N+L) → s q ≤ 3
  · exact Or.inl h
  push Not at h
  obtain ⟨q,hq,hq',hhi⟩ := h
  obtain ⟨y,hy⟩ := cover q hq hq'
  right
  intro p hp hp'
  by_contra! hlo
  obtain ⟨x,hx⟩ := cover p hp hp'
  have hm : c ∈ Icc ((s ∘ F) x) ((s ∘ F) y) := by
    simp only [Function.comp_apply,hx,hy]
    exact ⟨(hlo.trans hc.1).le,(hc.2.trans hhi).le⟩
  obtain ⟨z,hz⟩ := intermediate_value_univ x y (hs.comp hF) hm
  exact hmiss _ (hf z) hz

private theorem signs_on_the_same_strip (hν : 0 < ν) (hG : S.GeometryConditions)
    (hM : Measured S) (k : ArrowCore S) : CentralStrip S k := by
  classical
  let P := ASDGeometry.Complement S.completion
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace P := borel P
  obtain ⟨hs,h,hh,h₂,h₈,hd⟩ := (OriginalAnActualGaugeScoreMissesAnySufficientlySparseCell.sparse_score_control S hG hM).1 k
  intro L hL R hR
  obtain ⟨N,hN,c,hc,hmiss⟩ := missed_value S hν hG hM (score S k) h hs hh h₂ h₈ hd L hL R hR
  have ex (e : Bool) : ∃ d : ℝ, |d| = 1 ∧ ∀ q ∈ highEnd S e,
      altitude S q ∈ Icc N (N+L) → ‖gauge S k.val q 0 - d • unit0 S q 0‖^2 ≤ 3 := by
    rcases one_side_of_missed_value S hG _ hs.continuous (by linarith : 1 < N)
      hc hmiss e with hl | hr
    · refine ⟨1,abs_one,?_⟩
      intro q hq ht
      rw [one_smul]
      exact hl q hq ht
    · refine ⟨-1,by norm_num,?_⟩
      intro q hq ht
      let x := gauge S k.val q 0
      let y := unit0 S q 0
      have hx : ‖x‖ = 1 := GaugeZeroJetCompactLimit.gauge_frobenius_norm_one
        S.bundle S.endGeometry (ContinuousGauge.ofSmooth S.bundle k.val) q
      have hy : ‖y‖ = 1 := GaugeZeroJetCompactLimit.gauge_frobenius_norm_one
        S.bundle S.endGeometry (ContinuousGauge.identity S.bundle) q
      have hsum := parallelogram_law_with_norm ℝ x y
      rw [hx,hy] at hsum
      have hdiff : 1 ≤ ‖x-y‖^2 := hr q hq ht
      rw [neg_one_smul,sub_neg_eq_add]
      change ‖x+y‖^2 ≤ 3
      linarith
  choose δ hδ hbound using ex
  exact ⟨N,hN,δ,hδ,hbound⟩

theorem actual_signed_strips :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    0 < ν → S.GeometryConditions → Measured S →
    (∀ k : ArrowCore S, ∀ L : ℝ, 1 ≤ L → ∀ A : ℝ, 4 ≤ A →
      ∃ N : ℝ, A ≤ N ∧ ∃ δ : Bool → ℝ, (∀ e, |δ e| = 1) ∧
        ∀ (e : Bool) (q : P),
          (q.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∧
            1 < actualCompletedHeight disk q.val) →
          actualCompletedHeight disk q.val ∈ Set.Icc N (N+L) →
          ‖gauge S k.val q 0 - δ e • unit0 S q 0‖ ^ 2 ≤ 3) ∧
    (S.order = 4 → SmoothReferenceCut S ∧
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let compactDerivative := fun l : ArrowCore S =>
      let T := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E l.val)
      let DT := EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val T l.property.2.1
      ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
        ∀ q : P, q.val ∉ Q → ∀ v : TangentSpace (𝓡 4) q, ∀ w : E.Fiber q,
          ASDAdjoint.FrobeniusEnd.toEnd _ (DT q (fun _ => v)) w = 0
    (∀ z : ConnCore S, z.val.val = 0 →
      ∀ (k : ArrowCore S) (b : ConnCore S), coreArrow S k z b →
        ∀ ε : ℝ, 0 < ε → ∃ (l : ArrowCore S) (c : ConnCore S),
          coreArrow S l z c ∧ compactDerivative l ∧ dist (connRead S b) (connRead S c) < ε)) := by
  intro K disk ν omega S G P E g hν hG hM
  have hs := signs_on_the_same_strip S hν hG hM
  refine ⟨hs,?_⟩
  intro hk
  exact OriginalOneLateCentralStripProducesBothActualLinearStaircases.signed_linear_staircases
    S hν hG hM hk hs

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    0 < ν → S.GeometryConditions → Measured S →
    (∀ k : ArrowCore S, ∀ L : ℝ, 1 ≤ L → ∀ A : ℝ, 4 ≤ A →
      ∃ N : ℝ, A ≤ N ∧ ∃ δ : Bool → ℝ, (∀ e, |δ e| = 1) ∧
        ∀ (e : Bool) (q : P),
          (q.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∧
            1 < actualCompletedHeight disk q.val) →
          actualCompletedHeight disk q.val ∈ Set.Icc N (N+L) →
          ‖gauge S k.val q 0 - δ e • unit0 S q 0‖ ^ 2 ≤ 3) ∧
    (S.order = 4 → SmoothReferenceCut S ∧
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let compactDerivative := fun l : ArrowCore S =>
      let T := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E l.val)
      let DT := EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val T l.property.2.1
      ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
        ∀ q : P, q.val ∉ Q → ∀ v : TangentSpace (𝓡 4) q, ∀ w : E.Fiber q,
          ASDAdjoint.FrobeniusEnd.toEnd _ (DT q (fun _ => v)) w = 0
    (∀ z : ConnCore S, z.val.val = 0 →
      ∀ (k : ArrowCore S) (b : ConnCore S), coreArrow S k z b →
        ∀ ε : ℝ, 0 < ε → ∃ (l : ArrowCore S) (c : ConnCore S),
          coreArrow S l z c ∧ compactDerivative l ∧ dist (connRead S b) (connRead S c) < ε)) := actual_signed_strips.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryActualGaugeSuppliesItsOwnCommonSignedStrip
