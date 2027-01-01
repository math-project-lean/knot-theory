import KnotHolonomy.ContractRevision20261025.NativePaperPhysicalDictionary
import KnotHolonomy.Dots.Development.HolonomyPerturbation.GlobalTransport

/-! Actual matrix transport with full derivatives at the original endpoints. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise
open Set Topology unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
namespace KnotHolonomy.ContractRevision20261025.NativePaperTransportExistence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- Finite Volterra segments construct the actual matrix ODE without a
Lie-algebra restriction. This assertion makes no unitarity claim. -/
theorem exists_subdivision (B : C(ℝ, Matrix2)) {h C : ℝ}
    (hh : 0 < h) (hC : 0 ≤ C) (hsmall : h * C < 1)
    (hbound : ∀ t, ‖matrixLeftMultiplication (B t)‖ ≤ C) (n : ℕ) :
    ∃ U : ℝ → Matrix2, U 0 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) (n * h),
        HasDerivWithinAt U (-(B t * U t)) (Icc (0 : ℝ) (n * h)) t := by
  induction n with
  | zero =>
      refine ⟨fun _ => 1, rfl, ?_⟩
      intro t ht
      simp only [Nat.cast_zero, zero_mul, Icc_self]
      exact HasFDerivWithinAt.singleton
  | succ n ih =>
      obtain ⟨U, hinit, hU⟩ := ih
      let a : ℝ := n * h
      have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg n) hh.le
      have hs : ‖matrixSegmentCoefficient B a h‖ < 1 :=
        (matrixSegmentCoefficient_norm_le B a hh.le hC (fun t _ => hbound t)).trans_lt hsmall
      let V : ℝ → Matrix2 := fun t => matrixSegmentTransport B a h t * U a
      have hm : U a = V a := by
        dsimp [V]
        rw [matrixSegmentTransport_initial B a h hs, one_mul]
      have hV : ∀ t ∈ Icc a (a + h),
          HasDerivWithinAt V (-(B t * V t)) (Icc a (a + h)) t := by
        intro t ht
        exact matrixODE_right_mul B (matrixSegmentTransport B a h) (U a)
          (matrixSegmentTransport_hasDerivWithinAt B a hh hs ht)
      have hn : (↑(n + 1) : ℝ) * h = a + h := by dsimp [a]; push_cast; ring
      refine ⟨matrixIntervalGlue a U V, ?_, ?_⟩
      · rw [matrixIntervalGlue_left a U V ha, hinit]
      · intro t ht
        rw [hn] at ht ⊢
        exact matrixIntervalGlue_hasDerivWithinAt B U V ha (by linarith) hU hV hm ht

/-- Compactness supplies the bound used by the finite subdivision. -/
theorem exists_unitInterval (B : MatrixTimePath) :
    ∃ U : ℝ → Matrix2, U 0 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt U (-(matrixTimeExtend B t * U t)) (Icc (0 : ℝ) 1) t := by
  let C : ℝ := ‖matrixMultiplicationPath B‖
  obtain ⟨n, hn⟩ := exists_nat_gt (C + 1)
  have hC : 0 ≤ C := norm_nonneg (matrixMultiplicationPath B)
  have hnpos : (0 : ℝ) < n := by linarith
  have hh : 0 < (1 / (n : ℝ)) := one_div_pos.mpr hnpos
  have hsmall : (1 / (n : ℝ)) * C < 1 := by
    rw [one_div, ← div_eq_inv_mul]
    exact (div_lt_one hnpos).mpr (by linarith)
  have hbound : ∀ t, ‖matrixLeftMultiplication (matrixTimeExtend B t)‖ ≤ C := by
    intro t
    exact (matrixMultiplicationPath B).norm_coe_le_norm (projIcc 0 1 zero_le_one t)
  obtain ⟨U, hinit, hU⟩ := exists_subdivision (matrixTimeExtend B) hh hC hsmall hbound n
  have he : (n : ℝ) * (1 / n) = 1 := by field_simp
  exact ⟨U, hinit, he ▸ hU⟩

/-- Affine rescaling gives a genuine solution on every finite positive interval. -/
theorem exists_positiveInterval (a : ℝ → Matrix2) (ha : Continuous a)
    {L : ℝ} (hL : 0 < L) :
    ∃ U : ℝ → Matrix2, U 0 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) L,
        HasDerivWithinAt U (-(a t * U t)) (Icc (0 : ℝ) L) t := by
  let B : MatrixTimePath := ⟨fun s => L • a (L * s), by fun_prop⟩
  obtain ⟨V, hinit, hV⟩ := exists_unitInterval B
  let U : ℝ → Matrix2 := fun t => V (t / L)
  refine ⟨U, ?_, ?_⟩
  · simpa only [U, zero_div] using hinit
  · intro t ht
    have hmap : MapsTo (fun s : ℝ => s / L) (Icc 0 L) (Icc 0 1) := by
      intro s hs
      exact ⟨div_nonneg hs.1 hL.le, (div_le_one hL).mpr hs.2⟩
    have hv := hV (t / L) (hmap ht)
    have hd : HasDerivWithinAt (fun s : ℝ => s / L) (1 / L) (Icc 0 L) t := by
      simpa only [id_eq] using ((hasDerivAt_id t).div_const L).hasDerivWithinAt
    have hc := hv.scomp t hd hmap
    apply hc.congr_deriv
    simp only [matrixTimeExtend, ContinuousMap.coe_mk,
      projIcc_of_mem zero_le_one (hmap ht)]
    change (1 / L) • (-((L • a (L * (t / L))) * V (t / L))) =
      -(a t * V (t / L))
    have he : L * (t / L) = t := by field_simp
    rw [he, Matrix.smul_mul, smul_neg, smul_smul, one_div, inv_mul_cancel₀ hL.ne', one_smul]

/-- Forward and backward solutions glue on a larger interval. Consequently
the original closed interval has genuine two-sided derivatives at both ends. -/
theorem exists_fullDerivatives (a : ℝ → Matrix2) (ha : Continuous a)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ U : ℝ → Matrix2, U 0 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt U (-(a t * U t)) t := by
  let L : ℝ := T + 1
  have hL : 0 < L := by dsimp [L]; linarith
  obtain ⟨U, hUi, hU⟩ := exists_positiveInterval a ha hL
  obtain ⟨V, hVi, hV⟩ := exists_positiveInterval (fun s => -a (-s))
    (ha.comp continuous_neg).neg hL
  let W : ℝ → Matrix2 := fun t => V (-t)
  have hW : ∀ t ∈ Icc (-L) (0 : ℝ),
      HasDerivWithinAt W (-(a t * W t)) (Icc (-L) 0) t := by
    intro t ht
    have hmap : MapsTo (fun s : ℝ => -s) (Icc (-L) 0) (Icc 0 L) := by
      intro s hs
      exact ⟨neg_nonneg.mpr hs.2, by linarith [hs.1]⟩
    have hv := hV (-t) (hmap ht)
    have hd : HasDerivWithinAt (fun s : ℝ => -s) (-1) (Icc (-L) 0) t :=
      (hasDerivAt_id t).neg.hasDerivWithinAt
    have hc := hv.scomp t hd hmap
    apply hc.congr_deriv
    simp only [neg_neg, neg_mul, neg_smul, one_smul, W]
  have hmatch : W 0 = U 0 := by
    dsimp [W]
    rw [neg_zero, hVi, hUi]
  refine ⟨matrixIntervalGlue 0 W U, ?_, ?_⟩
  · rw [matrixIntervalGlue_left 0 W U le_rfl, hmatch, hUi]
  · intro t ht
    have htL : t ∈ Icc (-L) L := ⟨by linarith [ht.1], by dsimp [L]; linarith [ht.2]⟩
    have hg := matrixIntervalGlue_hasDerivWithinAt a W U
      (show -L ≤ 0 by linarith) hL.le hW hU hmatch htL
    apply hg.hasDerivAt
    exact Icc_mem_nhds (by linarith [ht.1]) (by dsimp [L]; linarith [ht.2])

open KnotHolonomy.FullContracts20261013 ASDNormalConventions

/-- This is the original transport relation, including its full endpoint
derivatives. The transported endpoint is constructed, not assumed. -/
theorem exists_originalRelation (a : ℝ → Matrix2) (ha : Continuous a) :
    ∃ H : Matrix2, ParallelTransportRelation a H := by
  obtain ⟨U, h0, hU⟩ := exists_fullDerivatives a ha
    (show 0 ≤ 2 * Real.pi by positivity)
  exact ⟨U (2 * Real.pi), U, h0, rfl, hU⟩

open scoped Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- Every specified original smooth connection, actual local frame and
actual smooth path admits the original endpoint transport relation. -/
theorem connection_transport_exists (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (F : NativeLocalFrame S) (gamma : ℝ → ASDGeometry.Complement S.completion)
    (hgamma : ∀ t, gamma t ∈ F.domain)
    (hsmooth : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
      ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma) :
    ∃ H : Matrix2, ParallelTransportRelation (connectionPathCoefficient S A F gamma hgamma) H :=
  exists_originalRelation _
    (NativePaperPhysicalDictionary.coefficient_continuous S A F gamma hgamma hsmooth)

/-- Existence also holds for the literal coefficient in the original reversed
path and Weyl frame; this is the actual coefficient already proved equal. -/
theorem paper_transport_exists (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (F : NativeLocalFrame S) (gamma : ℝ → ASDGeometry.Complement S.completion)
    (hgamma : ∀ t, gamma t ∈ F.domain)
    (hsmooth : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
      ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma) :
    ∃ Hpaper : Matrix2,
      ParallelTransportRelation (actualPaperConnectionPathCoefficient S A F gamma hgamma) Hpaper := by
  have hc := NativePaperPhysicalDictionary.coefficient_continuous S A F gamma hgamma hsmooth
  have hp : Continuous
      (paperMeridianConnection (connectionPathCoefficient S A F gamma hgamma)) :=
    (NativePaperMeridianODE.paperContinuous.continuous.comp
      (hc.comp (continuous_const.sub continuous_id))).neg
  have he : actualPaperConnectionPathCoefficient S A F gamma hgamma =
      paperMeridianConnection (connectionPathCoefficient S A F gamma hgamma) :=
    funext (NativePaperFrameCalculus.actual_coefficient S A F gamma hgamma hsmooth)
  rw [he]
  exact exists_originalRelation _ hp

/-- Both original transports exist for the same connection, frame and path,
and their actual endpoints satisfy the proved inverse-Weyl dictionary. -/
theorem physical_transport_pair (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (F : NativeLocalFrame S) (gamma : ℝ → ASDGeometry.Complement S.completion)
    (hgamma : ∀ t, gamma t ∈ F.domain)
    (hsmooth : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
      ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma) :
    ∃ H Hpaper : Matrix2,
      ParallelTransportRelation (connectionPathCoefficient S A F gamma hgamma) H ∧
      ParallelTransportRelation (actualPaperConnectionPathCoefficient S A F gamma hgamma) Hpaper ∧
      Hpaper = paperMatrix H⁻¹ := by
  obtain ⟨H, hH⟩ := connection_transport_exists S A F gamma hgamma hsmooth
  obtain ⟨Hpaper, hHP⟩ := paper_transport_exists S A F gamma hgamma hsmooth
  refine ⟨H, Hpaper, hH, hHP, ?_⟩
  have he : actualPaperConnectionPathCoefficient S A F gamma hgamma =
      paperMeridianConnection (connectionPathCoefficient S A F gamma hgamma) :=
    funext (NativePaperFrameCalculus.actual_coefficient S A F gamma hgamma hsmooth)
  rw [he] at hHP
  exact NativePaperMeridianODE.originalDictionaryOutput.1 _ H Hpaper
    (NativePaperPhysicalDictionary.coefficient_continuous S A F gamma hgamma hsmooth).continuousOn hH hHP

end KnotHolonomy.ContractRevision20261025.NativePaperTransportExistence
