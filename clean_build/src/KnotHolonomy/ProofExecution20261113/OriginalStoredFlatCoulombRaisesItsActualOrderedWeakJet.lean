import KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph
import KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombHasItsActualCompactWeakEquation
import KnotHolonomy.ProofExecution20261113.OriginalFlatCoulombSuppliesItsActualBufferedWeakFirstOrderEstimate
import KnotHolonomy.ProofExecution20261113.OriginalBufferedWeakFirstOrderLiftsItsActualOrderedJets
import KnotHolonomy.ProofExecution20261113.OriginalStrongColorLimitRecoversItsActualNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
import KnotHolonomy.ProofExecution20261113.OriginalHolonomyCoulombFieldsHaveTheirActualStrongThirdJets
import KnotHolonomy.ProofExecution20261113.OriginalLocalOrderedWeakRowsMultiplyByTheirActualCompactCutoff
import KnotHolonomy.ProofExecution20261113.OriginalFlatCoulombForcingKeepsItsActualOrderedWeakRows

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombRaisesItsActualOrderedWeakJet

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitValue)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)

def ExpectedActualStoredFlatCoulombRaisesItsSameOrderedWeakJet : Prop :=
  ∀ {K U P : Set E4} {d : ℕ} (basis : OrthonormalBasis (Fin d) ℝ V)
    {X : Submodule ℝ (Jet 2)} (stage : ℕ → NativeCoulombStage X)
    (L : NativeCoulombLimit K d) (x₀ : E4) (R : ℝ) (m : ℕ)
    (J : List (Fin 4) → Fin 4 → E4 → V),
    let W := Metric.ball x₀ R
    let O := Metric.ball x₀ (R / 4)
    let μW := (volume : Measure E4).restrict W
    let μO := (volume : Measure E4).restrict O
    IsCompact K → IsOpen U → U ⊆ K → U ⊆ Ball →
    0 < R → Metric.closedBall x₀ R ⊆ U → 3 ≤ m →
    NativeCoulombLimitOf U P basis stage L → J [] = nativeLimitValue basis L →
    (∀ s, s.length ≤ m → ∀ i, MemLp (J s i) 2 μW) →
    (∀ s, s.length < m → OriginalNativeAffineWeakRows W W (J s) (fun i => J (i :: s))) →
    ∃ J' : List (Fin 4) → Fin 4 → E4 → V,
      (∀ s, s.length ≤ m → J' s = J s) ∧
      (∀ s, s.length ≤ m + 1 → ∀ i, MemLp (J' s i) 2 μO) ∧
      (∀ s, s.length ≤ m → OriginalNativeAffineWeakRows O O (J' s) (fun i => J' (i :: s)))



open scoped Pointwise
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
  (Gram flatPrincipal quadraticRead nativePairRead sameSDRead)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (C4 firstWeakJet weakFirstOrder)
open OriginalStrongColorLimitRecoversItsActualNativeConnection
  (recoverNativeColorValue the_actual_native_limit_connection_keeps_its_original_weak_rows)
open OriginalPhysicalCoulombHasItsSameLocalW16 (coordinateDerivative)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalStoredFlatCoulombHasItsActualCompactWeakEquation
  (the_actual_stored_flat_coulomb_has_its_same_cutoff_weak_rows)
open OriginalFlatCoulombSuppliesItsActualBufferedWeakFirstOrderEstimate
  (the_actual_flat_coulomb_supplies_its_same_buffered_weak_first_order_estimate)
open OriginalBufferedWeakFirstOrderLiftsItsActualOrderedJets
  (the_actual_buffered_weak_first_order_lifts_its_same_ordered_jets)

open private pack pack_memLp packed_weak_jet WholeScalarRow smooth_D compact_D support_D
  add_first_weak sum_first_weak const_op_first_weak from
  KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombHasItsActualCompactWeakEquation
open private firstWeakJet_congr component_lebesgue_weak componentRe from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets
open private recoverNativeColorValue_memLp from
  KnotHolonomy.ProofExecution20261113.OriginalStrongColorLimitRecoversItsActualNativeConnection
open private firstWeakJet_unique from
  KnotHolonomy.ProofExecution20261113.OriginalHolonomyCoulombFieldsHaveTheirActualStrongThirdJets

set_option maxHeartbeats 20000000

private abbrev Word := List (Fin 4)
private abbrev NativeJet := Word → Fin 4 → E4 → V
private abbrev Coord := Fin 2 × Fin 2
private abbrev Operator := C4 →L[ℂ] C4

private def wordSplits (s : Word) : List (Word × Word) :=
  s.foldr (fun i (ps : List (Word × Word)) =>
    (ps.map (fun p => (i :: p.1, p.2))) ++ (ps.map (fun p => (p.1, i :: p.2)))) [([], [])]

private def cutoffJet (χ : E4 → ℝ) (J : NativeJet) (s : Word) (i : Fin 4) (x : E4) : V :=
  ((wordSplits s).map (fun p =>
    p.1.foldr (fun k g y => fderiv ℝ g y (S4StereographicMetric.basis k)) χ x • J p.2 i x)).sum

private def forcingJet (J : NativeJet) (s : Word) (a : Fin 4) (x : E4) : V :=
  -Fin.cases 0 (sameSDRead (1 : Gram) (nativePairRead (fun i j =>
    ((wordSplits s).map (fun p => bracket (J p.1 i x) (J p.2 j x))).sum))) a

private theorem native_cutoff {W : Set E4} {m : ℕ} {χ : E4 → ℝ} {J : NativeJet}
    (hW : IsOpen W) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχW : tsupport χ ⊆ W)
    (hJ : ∀ s, s.length ≤ m → ∀ i, MemLp (J s i) 2 (volume.restrict W))
    (hRows : ∀ s, s.length < m → OriginalNativeAffineWeakRows W W (J s) (fun j => J (j :: s))) :
    (∀ s, s.length ≤ m → ∀ i,
      Function.support (cutoffJet χ J s i) ⊆ tsupport χ ∧ MemLp (cutoffJet χ J s i) 2 volume) ∧
    (∀ s j, s.length < m → ∀ i,
      weakSixLocalDirection Set.univ (cutoffJet χ J s i) (cutoffJet χ J (j :: s) i) j) ∧
    (∀ s i x, (χ =ᶠ[𝓝 x] (fun _ => 1)) → cutoffJet χ J s i x = J s i x) := by
  have hComponent (i : Fin 4) :=
    OriginalLocalOrderedWeakRowsMultiplyByTheirActualCompactCutoff.the_actual_local_ordered_weak_rows_multiply_by_their_same_compact_cutoff
      V W m χ (fun s => J s i) hW hχ hχc hχW (fun s hs => hJ s hs i)
      (fun s j hs φ hφ hφc hφW => (hRows s hs).2.2 φ hφ hφc hφW j i)
  exact ⟨fun s hs i => (hComponent i).1 s hs,
    fun s j hs i => (hComponent i).2.1 s j hs, fun s i x hx => (hComponent i).2.2 s x hx⟩

private theorem project_whole_row {f g : E4 → V} {i : Fin 4}
    (T : V →L[ℝ] ℝ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (h : weakSixLocalDirection Set.univ f g i) :
    WholeScalarRow (fun x => T (f x)) (fun x => T (g x)) i := by
  intro φ hφ hφc
  have hφ2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hD2 : MemLp (D φ i) 2 volume :=
    (smooth_D hφ i).continuous.memLp_of_hasCompactSupport (compact_D hφc i)
  have hL : Integrable (fun x => φ x • g x) := memLp_one_iff_integrable.mp (hφ2.smul hg)
  have hR : Integrable (fun x => D φ i x • f x) := memLp_one_iff_integrable.mp (hD2.smul hf)
  have hEq : (∫ x, φ x • g x) = -(∫ x, D φ i x • f x) := by
    simpa only [Measure.restrict_univ] using h φ hφ hφc (subset_univ _)
  calc
    _ = T (∫ x, φ x • g x) := by
      simpa only [Function.comp_apply, map_smul, smul_eq_mul] using T.integral_comp_comm hL
    _ = -T (∫ x, D φ i x • f x) := by rw [hEq, map_neg]
    _ = _ := by
      rw [← T.integral_comp_comm hR]
      simp only [map_smul, smul_eq_mul]

private def packedNative {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (c : Fin d)
    (coord : Coord ≃ Fin 4) (A : Fin 4 → E4 → V) : E4 → C4 :=
  pack (fun s x => colorRead b c (A (coord s) x))

private theorem packed_native_zero {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (c : Fin d)
    (coord : Coord ≃ Fin 4) (A : Fin 4 → E4 → V) {x : E4}
    (h0 : ∀ i, A i x = 0) : packedNative b c coord A x = 0 := by
  apply PiLp.ext
  intro s
  change (colorRead b c (A (coord s) x) : ℂ) = 0
  rw [h0, map_zero, Complex.ofReal_zero]

private theorem packed_cutoff_nil {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (c : Fin d)
    (coord : Coord ≃ Fin 4) (χ : E4 → ℝ) (J : NativeJet) :
    packedNative b c coord (cutoffJet χ J []) = fun x => (χ x : ℂ) • packedNative b c coord (J []) x := by
  funext x
  apply PiLp.ext
  intro s
  change (colorRead b c (cutoffJet χ J [] (coord s) x) : ℂ) =
    (χ x : ℂ) * (colorRead b c (J [] (coord s) x) : ℂ)
  simp [cutoffJet, wordSplits, smul_eq_mul]

private theorem pack_native_jet {d m : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (c : Fin d)
    (coord : Coord ≃ Fin 4) {J : NativeJet} {S : Set E4}
    (hJ : ∀ s, s.length ≤ m → ∀ i, Function.support (J s i) ⊆ S ∧ MemLp (J s i) 2 volume)
    (hRows : ∀ s j, s.length < m → ∀ i, weakSixLocalDirection Set.univ (J s i) (J (j :: s) i) j) :
    (∀ s, s.length ≤ m → Function.support (packedNative b c coord (J s)) ⊆ S ∧
      MemLp (packedNative b c coord (J s)) 2 volume) ∧
    (∀ s j, s.length < m →
      firstWeakJet (packedNative b c coord (J s)) (packedNative b c coord (J (j :: s))) j) := by
  have hColor (s : Word) (hs : s.length ≤ m) (i : Coord) :
      MemLp (fun x => colorRead b c (J s (coord i) x)) 2 volume :=
    (colorRead b c).comp_memLp' (hJ s hs (coord i)).2
  refine ⟨fun s hs => ⟨?_, pack_memLp (hColor s hs)⟩, fun s j hs => ?_⟩
  · intro x hx
    by_contra hxS
    exact hx (packed_native_zero b c coord (J s) (fun i =>
      Function.notMem_support.mp (fun h => hxS ((hJ s hs i).1 h))))
  · have hj : (j :: s).length ≤ m := Nat.succ_le_of_lt hs
    exact packed_weak_jet (hColor s hs.le) (hColor (j :: s) hj)
      (fun i => project_whole_row (colorRead b c) (hJ s hs.le (coord i)).2
        (hJ (j :: s) hj (coord i)).2 (hRows s j hs (coord i)))

/-- Ordered global weak jets with the same base value agree through the available order. -/
private theorem agreement_of_ordered_jets {m : ℕ} {U V' : Word → E4 → C4}
    (h0 : U [] = V' [])
    (hU : ∀ s, s.length ≤ m → MemLp (U s) 2 volume)
    (hV : ∀ s, s.length ≤ m → MemLp (V' s) 2 volume)
    (hDU : ∀ s j, s.length < m → firstWeakJet (U s) (U (j :: s)) j)
    (hDV : ∀ s j, s.length < m → firstWeakJet (V' s) (V' (j :: s)) j) :
    ∀ s, s.length ≤ m → U s =ᵐ[volume] V' s := by
  intro s
  induction s with
  | nil => intro _; rw [h0]
  | cons j s ih =>
    intro hs
    have hs' : s.length < m := Nat.lt_of_succ_le hs
    have hOld := hV s hs'.le
    have hNewU := hU (j :: s) hs
    have hNewV := hV (j :: s) hs
    have hu : firstWeakJet (hOld.toLp (V' s)) (hNewU.toLp (U (j :: s))) j :=
      firstWeakJet_congr (hDU s j hs') ((ih hs'.le).trans hOld.coeFn_toLp.symm)
        hNewU.coeFn_toLp.symm
    have hv : firstWeakJet (hOld.toLp (V' s)) (hNewV.toLp (V' (j :: s))) j :=
      firstWeakJet_congr (hDV s j hs') hOld.coeFn_toLp.symm hNewV.coeFn_toLp.symm
    exact hNewU.coeFn_toLp.symm.trans ((firstWeakJet_unique hu hv) ▸ hNewV.coeFn_toLp)

private theorem native_rows_congr {O : Set E4} {A A' : Fin 4 → E4 → V}
    {J J' : Fin 4 → Fin 4 → E4 → V} (h : OriginalNativeAffineWeakRows O O A J)
    (hA : ∀ i, A i =ᵐ[volume.restrict O] A' i)
    (hJ : ∀ j i, J j i =ᵐ[volume.restrict O] J' j i) :
    OriginalNativeAffineWeakRows O O A' J' := by
  refine ⟨fun i => (h.1 i).ae_eq (hA i), fun j i => (h.2.1 j i).ae_eq (hJ j i), ?_⟩
  intro φ hφ hφc hφO j i
  have hLeft := integral_congr_ae ((hJ j i).mono fun x hx => congrArg (fun z => φ x • z) hx)
  have hRight := integral_congr_ae ((hA i).mono fun x hx => congrArg (fun z => D φ j x • z) hx)
  exact hLeft.symm.trans ((h.2.2 φ hφ hφc hφO j i).trans (congrArg Neg.neg hRight))



theorem the_actual_stored_flat_coulomb_raises_its_same_ordered_weak_jet :
    ExpectedActualStoredFlatCoulombRaisesItsSameOrderedWeakJet := by
  classical
  intro K U P d basis X stage L x₀ R m J W O μW μO hK hU hUK hUB hR hRU hm hL hJ0 hJ hRows
  let W₁ := Metric.ball x₀ (3 * R / 4)
  let Kc := Metric.closedBall x₀ R
  have hRW₁ : (3 * R / 4) < R := by linarith
  have hW₁W : W₁ ⊆ W := Metric.ball_subset_ball hRW₁.le
  let bump : ContDiffBump x₀ := ⟨R / 3, 2 * R / 3, by linarith, by linarith⟩
  let χ : E4 → ℝ := bump
  let S := tsupport χ
  have hχ : ContDiff ℝ ∞ χ := bump.contDiff
  have hχc : HasCompactSupport χ := bump.hasCompactSupport
  have hS' : S ⊆ W₁ := by
    rw [show S = Metric.closedBall x₀ (2 * R / 3) by
      change tsupport bump = _
      rw [bump.tsupport_eq]]
    exact Metric.closedBall_subset_ball (by linarith)
  have hSW : S ⊆ W := hS'.trans hW₁W
  have hPlateau : ∀ x ∈ O, χ =ᶠ[𝓝 x] (fun _ => 1) := by
    intro x hx
    exact bump.eventuallyEq_one_of_mem_ball (Metric.ball_subset_ball (show R / 4 ≤ R / 3 by linarith) hx)
  let Q : NativeJet := forcingJet J
  obtain ⟨hQ0, hQ, hQRows⟩ :=
    OriginalFlatCoulombForcingKeepsItsActualOrderedWeakRows.the_actual_flat_coulomb_forcing_keeps_its_same_ordered_weak_rows
      d basis x₀ R (3 * R / 4) m J (by linarith) hRW₁ (hRU.trans hUB) hm hJ hRows
  have hCutJ := native_cutoff Metric.isOpen_ball hχ hχc hSW hJ hRows
  have hCutQ := native_cutoff (J := Q) Metric.isOpen_ball hχ hχc hS' hQ hQRows
  let dχ : Fin 4 → E4 → ℝ := fun i => D χ i
  have hSχ (i : Fin 4) : tsupport (dχ i) ⊆ S := support_D i
  have hCutD (i : Fin 4) := native_cutoff Metric.isOpen_ball (smooth_D hχ i) (compact_D hχc i)
    ((hSχ i).trans hSW) hJ hRows
  let coord : Coord ≃ Fin 4 := finProdFinEquiv
  obtain ⟨η, M, _, _, hη, hM, hSmoothCoeff, hLift, hEstimate⟩ :=
    the_actual_flat_coulomb_supplies_its_same_buffered_weak_first_order_estimate S 1 coord hχc zero_lt_one
  let coeff : Fin 4 → E4 → Operator := fun i x => (η x : ℂ) • M i
  have hCoeffFlat (i : Fin 4) (x : E4) (hx : x ∈ S) : fderiv ℝ (coeff i) x = 0 := by
    have hLocal : coeff i =ᶠ[𝓝 x] fun _ => M i := by
      filter_upwards [Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self (show (0 : ℝ) < 1 by norm_num) :
          x ∈ Metric.ball x 1)] with y hy
      have hy' : y - x ∈ Metric.closedBall (0 : E4) 1 := by
        apply Metric.mem_closedBall.mpr
        rw [dist_zero_right, ← dist_eq_norm]
        exact (Metric.mem_ball.mp hy).le
      have hyS : y ∈ S + Metric.closedBall (0 : E4) 1 := by
        have h := Set.add_mem_add hx hy'
        convert h using 1
        abel
      simp [coeff, hη y hyS]
    rw [hLocal.fderiv_eq, fderiv_const_apply]
  have hGain (c : Fin d) : ∃ T : Word → E4 → C4,
      (∀ s, s.length ≤ m + 1 → MemLp (T s) 2 volume) ∧
      (∀ s j, s.length ≤ m → firstWeakJet (T s) (T (j :: s)) j) ∧
      (∀ s, s.length ≤ m → T s =ᵐ[volume] packedNative basis c coord (cutoffJet χ J s)) := by
    let row := packedNative basis c coord
    let A := nativeLimitValue basis L
    let Q0 : Fin 4 → E4 → V := fun a x => -quadraticRead (1 : Gram) (fun i => A i x) a
    let v : E4 → C4 := fun x => (χ x : ℂ) • row A x
    let g : E4 → C4 := fun x => (χ x : ℂ) • row Q0 x + ∑ i : Fin 4, M i ((dχ i x : ℂ) • row A x)
    -- The forcing consists of the cutoff nonlinearity and the four cutoff-derivative terms.
    let FQ : Word → E4 → C4 := fun s => row (cutoffJet χ Q s)
    let FD : Fin 4 → Word → E4 → C4 := fun i s x => M i (row (cutoffJet (dχ i) J s) x)
    let F : Word → E4 → C4 := fun s x => FQ s x + ∑ i : Fin 4, FD i s x
    have hPackedJ := pack_native_jet basis c coord hCutJ.1 hCutJ.2.1
    have hPackedQ := pack_native_jet basis c coord hCutQ.1 hCutQ.2.1
    have hPackedD (i : Fin 4) := pack_native_jet basis c coord (hCutD i).1 (hCutD i).2.1
    have hDmem (i : Fin 4) (s : Word) (hs : s.length ≤ m) : MemLp (FD i s) 2 volume :=
      (M i).comp_memLp' ((hPackedD i).1 s hs).2
    have hSum (s : Word) (hs : s.length ≤ m) : MemLp (fun x => ∑ i : Fin 4, FD i s x) 2 volume :=
      memLp_finsetSum' Finset.univ fun i _ => hDmem i s hs
    have hF (s : Word) (hs : s.length ≤ m) : Function.support (F s) ⊆ S ∧ MemLp (F s) 2 volume := by
      refine ⟨?_, ((hPackedQ.1 s hs).2).add (hSum s hs)⟩
      intro x hx
      by_contra hxS
      have hQzero : FQ s x = 0 := Function.notMem_support.mp (fun h => hxS ((hPackedQ.1 s hs).1 h))
      have hDzero (i : Fin 4) : FD i s x = 0 := by
        have h0 : row (cutoffJet (dχ i) J s) x = 0 :=
          Function.notMem_support.mp (fun h => hxS ((hSχ i) (((hPackedD i).1 s hs).1 h)))
        simp [FD, h0]
      exact hx (by simp [F, hQzero, hDzero])
    have hFRows (s : Word) (j : Fin 4) (hs : s.length < m) : firstWeakJet (F s) (F (j :: s)) j := by
      have hj : (j :: s).length ≤ m := Nat.succ_le_of_lt hs
      exact add_first_weak (hPackedQ.1 s hs.le).2 (hSum s hs.le) (hPackedQ.1 (j :: s) hj).2
        (hSum (j :: s) hj) (hPackedQ.2 s j hs)
        (sum_first_weak (fun i _ => hDmem i s hs.le) (fun i _ => hDmem i (j :: s) hj)
          (fun i _ => const_op_first_weak (M i) ((hPackedD i).2 s j hs)))
    have hBase : Q [] = Q0 := by
      funext a x
      change forcingJet J [] a x = _
      simpa only [forcingJet, wordSplits, Q0, A, hJ0] using hQ0 a x
    have hF0 : F [] = g := by
      funext x
      simp only [F, FQ, FD, g, row, packed_cutoff_nil, hBase, hJ0, A]
    have hv0 : v = row (cutoffJet χ J []) := by
      rw [show row (cutoffJet χ J []) = fun x => (χ x : ℂ) • row (J []) x from
        packed_cutoff_nil basis c coord χ J, hJ0]
    have hCut :=
      the_actual_stored_flat_coulomb_has_its_same_cutoff_weak_rows (Kc := Kc) (W := W)
        basis stage L χ c coord M hK hU hUK hUB (isCompact_closedBall _ _) hRU
        Metric.isOpen_ball Metric.ball_subset_closedBall hL hχ hχc hSW hM
    have hvS : Function.support v ⊆ S := hCut.2.1.1
    have hv : MemLp v 2 volume := hCut.2.1.2
    have hWeak : weakFirstOrder (fun j _ => M j) (fun _ => 0) v g := hCut.2.2.2.2.2
    have hBuffered : weakFirstOrder coeff (fun _ => 0) v (F []) := by
      rw [hF0]
      exact hLift v g hvS hWeak
    obtain ⟨T, hT0, hT, hTRows, _⟩ :=
      the_actual_buffered_weak_first_order_lifts_its_same_ordered_jets
        m coeff S v F 1 1 hSmoothCoeff hχc hCoeffFlat hvS hv hBuffered
        hF hFRows zero_le_one zero_lt_one hEstimate
    refine ⟨T, fun s hs => (hT s hs).2, hTRows, ?_⟩
    exact agreement_of_ordered_jets (hT0.trans hv0) (fun s hs => (hT s (by omega)).2)
      (fun s hs => (hPackedJ.1 s hs).2) (fun s j hs => hTRows s j hs.le) hPackedJ.2
  choose T hT hTRows hSame using hGain
  let readColor : Fin d → Word → Fin 4 → E4 → ℝ := fun c s i x => (T c s x (coord.symm i)).re
  let recover : NativeJet := fun s i x => recoverNativeColorValue basis (fun c => readColor c s i) x
  have hColorMem (c : Fin d) (s : Word) (hs : s.length ≤ m + 1) (i : Fin 4) :
      MemLp (readColor c s i) 2 μO :=
    ((hT c s hs).continuousLinearMap_comp (componentRe (coord.symm i))).mono_measure Measure.restrict_le_self
  have hReRows (s : Word) (hs : s.length ≤ m) :
      OriginalNativeAffineWeakRows O O (recover s) (fun j => recover (j :: s)) := by
    have hCons (j : Fin 4) : (j :: s).length ≤ m + 1 := by simp only [List.length_cons]; omega
    exact the_actual_native_limit_connection_keeps_its_original_weak_rows O O d basis
      (fun c => readColor c s) (fun c j => readColor c (j :: s))
      (fun c => hColorMem c s (by omega)) (fun c j => hColorMem c (j :: s) (hCons j))
      (fun φ hφ hφc hφO c j i => by
        have hComponent := component_lebesgue_weak (O := O) (hT c s (by omega))
          (hT c (j :: s) (hCons j)) (hTRows c s j hs) (coord.symm i)
        simpa only [readColor, coordinateDerivative, mul_comm] using (hComponent φ hφ hφc hφO).2.2)
  have hRecMem (s : Word) (hs : s.length ≤ m + 1) (i : Fin 4) : MemLp (recover s i) 2 μO := by
    exact recoverNativeColorValue_memLp basis _ (fun c => hColorMem c s hs i)
  have hReOld (s : Word) (hs : s.length ≤ m) (i : Fin 4) :
      recover s i =ᵐ[μO] J s i := by
    have allColors : ∀ᵐ x ∂μO, ∀ c, T c s x = packedNative basis c coord (cutoffJet χ J s) x :=
      ae_all_iff.mpr (fun c => (hSame c s hs).filter_mono (ae_mono Measure.restrict_le_self))
    filter_upwards [allColors, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxO
    change (∑ c, (T c s x (coord.symm i)).re • basis c) = J s i x
    rw [← basis.sum_repr (J s i x)]
    apply Finset.sum_congr rfl
    intro c _
    rw [hx c]
    change (colorRead basis c (cutoffJet χ J s (coord (coord.symm i)) x) : ℂ).re • basis c = _
    rw [Complex.ofReal_re, coord.apply_symm_apply, hCutJ.2.2 s i x (hPlateau x hxO)]
    rfl
  -- Use the original functions through order m and reconstruct only the newly obtained slots.
  let J' : NativeJet := fun s => if s.length ≤ m then J s else recover s
  have hReEq (s : Word) (i : Fin 4) : recover s i =ᵐ[μO] J' s i := by
    by_cases hs : s.length ≤ m
    · simpa only [J', ite_eq_left hs] using hReOld s hs i
    · simpa only [J', ite_eq_right hs] using (EventuallyEq.rfl : recover s i =ᵐ[μO] recover s i)
  refine ⟨J', fun s hs => ite_eq_left hs, fun s hs i => (hRecMem s hs i).ae_eq (hReEq s i), ?_⟩
  exact fun s hs => native_rows_congr (hReRows s hs) (hReEq s) (fun j => hReEq (j :: s))

end KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombRaisesItsActualOrderedWeakJet

