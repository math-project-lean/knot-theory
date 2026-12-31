import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndPatchHasItsExactCompactLeftGraphDefects
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseReadsItsActualAngularSquareAndMixedJets
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCylinderTestsHaveTheirActualGraphAndGreenPairing

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff InnerProductSpace BigOperators ENNReal _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 23000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDExactEndParametricesActOnTheirSameClosedTailGraph

universe u v


section TailGraph

variable {L H : Type*}
  [NormedAddCommGroup L] [NormedSpace ℂ L]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- A parameter belongs to the common tail domain when its value and both outputs
are fixed by restriction followed by zero extension into the ambient space. -/
private def tailDomain (P T B Bo : L →L[ℂ] L) : Submodule ℂ L :=
  (P.comp T - T).toLinearMap.ker ⊓ ((P.comp B - B).toLinearMap.ker ⊓ (P.comp Bo - Bo).toLinearMap.ker)

private theorem mem_tailDomain (P T B Bo : L →L[ℂ] L) (w : L) :
    w ∈ tailDomain P T B Bo ↔ P (T w) = T w ∧ P (B w) = B w ∧ P (Bo w) = Bo w := by
  simp only [tailDomain, Submodule.mem_inf, LinearMap.mem_ker]
  change ((P.comp T - T) w = 0 ∧ (P.comp B - B) w = 0 ∧ (P.comp Bo - Bo) w = 0) ↔ _
  simp only [sub_apply, ContinuousLinearMap.comp_apply, sub_eq_zero]

private theorem isClosed_tailDomain (P T B Bo : L →L[ℂ] L) :
    IsClosed (tailDomain P T B Bo : Set L) :=
  (P.comp T - T).isClosed_ker.inter
    ((P.comp B - B).isClosed_ker.inter (P.comp Bo - Bo).isClosed_ker)

/-- The output coordinate continuously recovers the common parameter in either graph. -/
private theorem closed_partial_graph {D : Submodule ℂ L} (hD : IsClosed (D : Set L))
    (X N : L →L[ℂ] H) (I : H →L[ℂ] L)
    (hX : Function.Injective (X.comp D.subtypeL))
    (hI : ∀ w : D, I (N w.val) = w.val) :
    ∃ G : H →ₗ.[ℂ] H, IsClosed (G.graph : Set (H × H)) ∧
      ∀ x y : H, (x, y) ∈ G.graph ↔ ∃ w : D, X w.val = x ∧ N w.val = y := by
  let XD := X.comp D.subtypeL
  let ND := N.comp D.subtypeL
  let equiv := LinearEquiv.ofInjective XD.toLinearMap hX
  let G : H →ₗ.[ℂ] H :=
    ⟨LinearMap.range XD.toLinearMap, ND.toLinearMap.comp equiv.symm.toLinearMap⟩
  have hG (x y : H) : (x, y) ∈ G.graph ↔ ∃ w : D, X w.val = x ∧ N w.val = y := by
    rw [LinearPMap.mem_graph_iff]
    constructor
    · rintro ⟨z, hx, hy⟩
      exact ⟨equiv.symm z, by
        calc
          X (equiv.symm z).val = (equiv (equiv.symm z)).val := rfl
          _ = z.val := congrArg Subtype.val (equiv.apply_symm_apply z)
          _ = x := hx, hy⟩
    · rintro ⟨w, hx, hy⟩
      refine ⟨equiv w, hx, ?_⟩
      change N (equiv.symm (equiv w)).val = y
      rw [equiv.symm_apply_apply]
      exact hy
  refine ⟨G, ?_, hG⟩
  have hclosed : IsClosed {p : H × H | I p.2 ∈ D ∧ X (I p.2) = p.1 ∧ N (I p.2) = p.2} :=
    (IsClosed.preimage (I.continuous.comp continuous_snd) hD).inter
      ((isClosed_eq (X.continuous.comp (I.continuous.comp continuous_snd))
          continuous_fst).inter
        (isClosed_eq (N.continuous.comp (I.continuous.comp continuous_snd))
          continuous_snd))
  convert hclosed using 1
  ext p
  rcases p with ⟨x, y⟩
  change (x, y) ∈ G.graph ↔ I y ∈ D ∧ X (I y) = x ∧ N (I y) = y
  rw [hG]
  constructor
  · rintro ⟨w, hx, hy⟩
    have hw : I y = w.val := hy ▸ hI w
    exact ⟨by rw [hw]; exact w.property, by simpa only [hw] using hx,
      by simpa only [hw] using hy⟩
  · rintro ⟨hw, hx, hy⟩
    exact ⟨⟨I y, hw⟩, hx, hy⟩

private theorem read_restricted_comp {D : Submodule ℂ L}
    (R : L →L[ℂ] H) (J : H →L[ℂ] L) (hRJ : R.comp J = ContinuousLinearMap.id ℂ H)
    (T : L →L[ℂ] L) (W : H →L[ℂ] L) (Y : H →L[ℂ] H)
    (hW : ∀ f, W f ∈ D) (h : T.comp W = J.comp Y) :
    (R.comp (T.comp D.subtypeL)).comp (W.codRestrict D hW) = Y := by
  ext f
  change R (T (W f)) = Y f
  rw [show T (W f) = J (Y f) from DFunLike.congr_fun h f]
  exact DFunLike.congr_fun hRJ (Y f)

private theorem restrict_defect {D : Submodule ℂ L} (hD : IsClosed (D : Set L))
    (G : D →L[ℂ] D) (W : H →L[ℂ] D) (N : D →L[ℂ] H)
    (G₀ E : L →L[ℂ] L) (W₀ : H →L[ℂ] L) (R : L →L[ℂ] H)
    (hG : ∀ w : D, (G w).val = G₀ w.val)
    (hW : ∀ f, (W f).val = W₀ f)
    (hN : ∀ w : D, N w = R w.val)
    (law : G₀ - W₀.comp R = E) (hE : IsCompactOperator E) :
    (∀ w : D, ((G - W.comp N) w).val = E w.val) ∧ IsCompactOperator (G - W.comp N) := by
  have hval (w : D) : ((G - W.comp N) w).val = E w.val := by
    change (G w).val - (W (N w)).val = E w.val
    rw [hG, hW, hN]
    exact DFunLike.congr_fun law w.val
  refine ⟨hval, ?_⟩
  have hmem (w : D) : E (D.subtypeL w) ∈ D := by
    change E w.val ∈ D
    rw [← hval w]
    exact ((G - W.comp N) w).property
  have hEq : (G - W.comp N : D →L[ℂ] D) = (E.comp D.subtypeL).codRestrict D hmem := by
    apply ContinuousLinearMap.ext
    intro w
    exact Subtype.ext (hval w)
  rw [hEq]
  exact (hE.comp_clm D.subtypeL).codRestrict hmem hD

/-- Restrict the ambient parametrices once the value and both normal outputs
are supported on the tail. -/
private theorem restrict_tail_parametrices
    (C : ℝ) (zeroExtend : H →ₗᵢ[ℂ] L) (readTail : L →L[ℂ] H)
    (T0 B Bo Ip Im Gfar Gbody : L →L[ℂ] L)
    (Wp Wm Wbp Wbm : H →L[ℂ] L)
    (Xp Xm Xbp Xbm Qp Qm Qbp Qbm : H →L[ℂ] H)
    (LpDef LmDef LbpDef LbmDef : L →L[ℂ] L)
    (hRJ : readTail.comp zeroExtend.toContinuousLinearMap = ContinuousLinearMap.id ℂ H)
    (hTinj : Function.Injective T0)
    (hIpL : Ip.comp B = ContinuousLinearMap.id ℂ L)
    (hImL : Im.comp Bo = ContinuousLinearMap.id ℂ L)
    (hIpNorm : ‖Ip‖ ≤ C) (hImNorm : ‖Im‖ ≤ C)
    (hFarD : ∀ w, Gfar w ∈ tailDomain (zeroExtend.toContinuousLinearMap.comp readTail) T0 B Bo)
    (hBodyD : ∀ w : tailDomain (zeroExtend.toContinuousLinearMap.comp readTail) T0 B Bo,
      Gbody w.val ∈ tailDomain (zeroExtend.toContinuousLinearMap.comp readTail) T0 B Bo)
    (hWpD : ∀ f, Wp f ∈ tailDomain (zeroExtend.toContinuousLinearMap.comp readTail) T0 B Bo)
    (hWmD : ∀ f, Wm f ∈ tailDomain (zeroExtend.toContinuousLinearMap.comp readTail) T0 B Bo)
    (hWbpD : ∀ f, Wbp f ∈ tailDomain (zeroExtend.toContinuousLinearMap.comp readTail) T0 B Bo)
    (hWbmD : ∀ f, Wbm f ∈ tailDomain (zeroExtend.toContinuousLinearMap.comp readTail) T0 B Bo)
    (hTWp : T0.comp Wp = zeroExtend.toContinuousLinearMap.comp Xp)
    (hTWm : T0.comp Wm = zeroExtend.toContinuousLinearMap.comp Xm)
    (hTWbp : T0.comp Wbp = zeroExtend.toContinuousLinearMap.comp Xbp)
    (hTWbm : T0.comp Wbm = zeroExtend.toContinuousLinearMap.comp Xbm)
    (hBWp : B.comp Wp = zeroExtend.toContinuousLinearMap.comp Qp)
    (hBoWm : Bo.comp Wm = zeroExtend.toContinuousLinearMap.comp Qm)
    (hBWbp : B.comp Wbp = zeroExtend.toContinuousLinearMap.comp Qbp)
    (hBoWbm : Bo.comp Wbm = zeroExtend.toContinuousLinearMap.comp Qbm)
    (hLeftp : Gfar.comp Gfar - Wp.comp (readTail.comp B) = LpDef)
    (hLeftm : Gfar.comp Gfar - Wm.comp (readTail.comp Bo) = LmDef)
    (hLeftbp : Gbody.comp (Gfar.comp Gfar) - Wbp.comp (readTail.comp B) = LbpDef)
    (hLeftbm : Gbody.comp (Gfar.comp Gfar) - Wbm.comp (readTail.comp Bo) = LbmDef)
    (hLeftpCompact : IsCompactOperator LpDef) (hLeftmCompact : IsCompactOperator LmDef)
    (hLeftbpCompact : IsCompactOperator LbpDef) (hLeftbmCompact : IsCompactOperator LbmDef) :
    let J := zeroExtend.toContinuousLinearMap;
    let Ftail := J.comp readTail;
    ∃ D : Submodule ℂ L,
      IsClosed (D : Set L) ∧
      (∀ w : L, w ∈ D ↔
        Ftail (T0 w) = T0 w ∧ Ftail (B w) = B w ∧ Ftail (Bo w) = Bo w) ∧
      ∃ (X Np Nm : D →L[ℂ] H),
        (∀ w : D, X w = readTail (T0 w.val) ∧
          Np w = readTail (B w.val) ∧ Nm w = readTail (Bo w.val)) ∧
        (∀ w : D, J (X w) = T0 w.val ∧
          J (Np w) = B w.val ∧ J (Nm w) = Bo w.val) ∧
        Function.Injective X ∧
        (∀ w : D, ‖w‖ ≤ C * ‖Np w‖ ∧ ‖w‖ ≤ C * ‖Nm w‖) ∧
        ∃ (NpTail NmTail : H →ₗ.[ℂ] H),
          IsClosed (NpTail.graph : Set (H × H)) ∧
          IsClosed (NmTail.graph : Set (H × H)) ∧
          (∀ x y : H, (x,y) ∈ NpTail.graph ↔
            ∃ w : D, X w = x ∧ Np w = y) ∧
          (∀ x y : H, (x,y) ∈ NmTail.graph ↔
            ∃ w : D, X w = x ∧ Nm w = y) ∧
          ∃ (GfD GbD : D →L[ℂ] D) (WpD WmD WbpD WbmD : H →L[ℂ] D),
            (∀ w : D, (GfD w).val = Gfar w.val ∧
              (GbD w).val = Gbody w.val) ∧
            (∀ f : H, (WpD f).val = Wp f ∧ (WmD f).val = Wm f ∧
              (WbpD f).val = Wbp f ∧ (WbmD f).val = Wbm f) ∧
            X.comp WpD = Xp ∧ X.comp WmD = Xm ∧
            X.comp WbpD = Xbp ∧ X.comp WbmD = Xbm ∧
            Np.comp WpD = Qp ∧ Nm.comp WmD = Qm ∧
            Np.comp WbpD = Qbp ∧
            Nm.comp WbmD = Qbm ∧
            let SqD := GfD.comp GfD;
            let OverD := GbD.comp SqD;
            ∃ (EpD EmD EbpD EbmD : D →L[ℂ] D),
              (∀ w : D, (EpD w).val = LpDef w.val ∧
                (EmD w).val = LmDef w.val ∧
                (EbpD w).val = LbpDef w.val ∧
                (EbmD w).val = LbmDef w.val) ∧
              SqD - WpD.comp Np = EpD ∧ SqD - WmD.comp Nm = EmD ∧
              OverD - WbpD.comp Np = EbpD ∧ OverD - WbmD.comp Nm = EbmD ∧
              IsCompactOperator EpD ∧ IsCompactOperator EmD ∧
              IsCompactOperator EbpD ∧ IsCompactOperator EbmD := by
  let J := zeroExtend.toContinuousLinearMap
  let Ftail := J.comp readTail
  let D := tailDomain Ftail T0 B Bo
  have hD : IsClosed (D : Set L) := isClosed_tailDomain Ftail T0 B Bo
  have hMem := mem_tailDomain Ftail T0 B Bo
  let X := readTail.comp (T0.comp D.subtypeL)
  let Np := readTail.comp (B.comp D.subtypeL)
  let Nm := readTail.comp (Bo.comp D.subtypeL)
  have hReextend (w : D) : J (X w) = T0 w.val ∧ J (Np w) = B w.val ∧ J (Nm w) = Bo w.val :=
    (hMem w.val).mp w.property
  have hX : Function.Injective X := by
    intro x y hxy
    apply Subtype.ext
    apply hTinj
    rw [← (hReextend x).1, ← (hReextend y).1, hxy]
  have hRecoverp (w : D) : Ip (J (Np w)) = w.val := by
    rw [(hReextend w).2.1]
    exact DFunLike.congr_fun hIpL w.val
  have hRecoverm (w : D) : Im (J (Nm w)) = w.val := by
    rw [(hReextend w).2.2]
    exact DFunLike.congr_fun hImL w.val
  have hBound (w : D) : ‖w‖ ≤ C * ‖Np w‖ ∧ ‖w‖ ≤ C * ‖Nm w‖ := by
    constructor
    · calc
        ‖w‖ = ‖Ip (J (Np w))‖ := congrArg norm (hRecoverp w).symm
        _ ≤ ‖Ip‖ * ‖J (Np w)‖ := Ip.le_opNorm _
        _ ≤ C * ‖Np w‖ := by
          rw [show ‖J (Np w)‖ = ‖Np w‖ from zeroExtend.norm_map _]
          exact mul_le_mul_of_nonneg_right hIpNorm (norm_nonneg _)
    · calc
        ‖w‖ = ‖Im (J (Nm w))‖ := congrArg norm (hRecoverm w).symm
        _ ≤ ‖Im‖ * ‖J (Nm w)‖ := Im.le_opNorm _
        _ ≤ C * ‖Nm w‖ := by
          rw [show ‖J (Nm w)‖ = ‖Nm w‖ from zeroExtend.norm_map _]
          exact mul_le_mul_of_nonneg_right hImNorm (norm_nonneg _)
  obtain ⟨NpTail, hClosedp, hGraphp⟩ :=
    closed_partial_graph hD (readTail.comp T0) (readTail.comp B) (Ip.comp J) hX hRecoverp
  obtain ⟨NmTail, hClosedm, hGraphm⟩ :=
    closed_partial_graph hD (readTail.comp T0) (readTail.comp Bo) (Im.comp J) hX hRecoverm

  let GfD := (Gfar.comp D.subtypeL).codRestrict D (fun w => hFarD w.val)
  let GbD := (Gbody.comp D.subtypeL).codRestrict D hBodyD
  let WpD := Wp.codRestrict D hWpD
  let WmD := Wm.codRestrict D hWmD
  let WbpD := Wbp.codRestrict D hWbpD
  let WbmD := Wbm.codRestrict D hWbmD
  refine ⟨D, hD, hMem, X, Np, Nm, fun _ => ⟨rfl, rfl, rfl⟩, hReextend, hX, hBound,
    NpTail, NmTail, hClosedp, hClosedm, hGraphp, hGraphm, GfD, GbD, WpD, WmD, WbpD, WbmD,
    fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    read_restricted_comp readTail J hRJ T0 Wp _ hWpD hTWp,
    read_restricted_comp readTail J hRJ T0 Wm _ hWmD hTWm,
    read_restricted_comp readTail J hRJ T0 Wbp _ hWbpD hTWbp,
    read_restricted_comp readTail J hRJ T0 Wbm _ hWbmD hTWbm,
    read_restricted_comp readTail J hRJ B Wp _ hWpD hBWp,
    read_restricted_comp readTail J hRJ Bo Wm _ hWmD hBoWm,
    read_restricted_comp readTail J hRJ B Wbp _ hWbpD hBWbp,
    read_restricted_comp readTail J hRJ Bo Wbm _ hWbmD hBoWbm, ?_⟩
  intro SqD OverD
  obtain ⟨hEpD, hEpDCompact⟩ := restrict_defect hD SqD WpD Np _ _ Wp (readTail.comp B)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hLeftp hLeftpCompact
  obtain ⟨hEmD, hEmDCompact⟩ := restrict_defect hD SqD WmD Nm _ _ Wm (readTail.comp Bo)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hLeftm hLeftmCompact
  obtain ⟨hEbpD, hEbpDCompact⟩ := restrict_defect hD OverD WbpD Np _ _ Wbp (readTail.comp B)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hLeftbp hLeftbpCompact
  obtain ⟨hEbmD, hEbmDCompact⟩ := restrict_defect hD OverD WbmD Nm _ _ Wbm (readTail.comp Bo)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hLeftbm hLeftbmCompact
  exact ⟨SqD - WpD.comp Np, SqD - WmD.comp Nm, OverD - WbpD.comp Np, OverD - WbmD.comp Nm,
    fun w => ⟨hEpD w, hEmD w, hEbpD w, hEbmD w⟩, rfl, rfl, rfl, rfl,
    hEpDCompact, hEmDCompact, hEbpDCompact, hEbmDCompact⟩

end TailGraph

private theorem local_constant_derivatives (m : ℝ → ℝ) (c : ℝ)
    (hm : ∀ t < 2, m t = c) :
    ∀ t < 2, deriv m t = 0 ∧ deriv (deriv m) t = 0 := by
  have hfirst (t : ℝ) (ht : t < 2) : deriv m t = 0 := by
    have he : m =ᶠ[𝓝 t] (fun _ => c) := (show ∀ᶠ s in 𝓝 t, s < 2 from Iio_mem_nhds ht).mono fun s hs => hm s hs
    simpa using he.deriv_eq
  intro t ht
  have he : deriv m =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) :=
    (show ∀ᶠ s in 𝓝 t, s < 2 from Iio_mem_nhds ht).mono fun s hs => hfirst s hs
  exact ⟨hfirst t ht, by simpa using he.deriv_eq⟩

private theorem multiplier_fixed {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {μ : Measure ℝ} (S : Set ℝ)
    (P M : Lp V 2 μ →L[ℂ] Lp V 2 μ)
    (hP : ∀ f : Lp V 2 μ, (fun t : ℝ => P f t) =ᵐ[μ] S.indicator (fun t => f t))
    (m : ℝ → ℝ) (hM : ∀ f : Lp V 2 μ, (fun t : ℝ => M f t) =ᵐ[μ]
      fun t => (m t : ℂ) • f t)
    (f : Lp V 2 μ) (hf : P f = f ∨ ∀ t ∉ S, m t = 0) :
    P (M f) = M f := by
  have hz : ∀ᵐ t ∂μ, t ∉ S → f t = 0 ∨ m t = 0 := by
    rcases hf with h | h
    · filter_upwards [hP f] with t ht htS
      left
      simpa only [h, Set.indicator_of_notMem htS] using ht
    · exact Filter.Eventually.of_forall fun t ht => Or.inr (h t ht)
  apply Lp.ext
  filter_upwards [hP (M f), hM f, hz] with t ht hMt hzt
  by_cases htS : t ∈ S
  · simpa only [Set.indicator_of_mem htS] using ht
  · rw [ht, Set.indicator_of_notMem htS, hMt]
    rcases hzt htS with hfzero | hmzero
    · rw [hfzero, smul_zero]
    · rw [hmzero, Complex.ofReal_zero, zero_smul]

theorem the_same_two_ended_parametrices_have_both_defects_on_the_closed_tail_graph :
    ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
      ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ) (e : Bool)
        (TB : V →ₗ.[ℂ] V),
        (∀ x y, (x,y) ∈ TB.graph ↔
          ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
        (∀ j : ℕ, 0 ≤ freq e j) →
        (∀ R : ℝ, Set.Finite {j : ℕ | freq e j ≤ R}) →
        let dt := (volume : Measure ℝ);
        let L := Lp (α := ℝ) V 2 dt;
        let F := scalarFourierModes b;
        let q := normalWeight freq e;
        let τ := normalTimeFrequency;
        let ang := fun a : ℝ × ℕ => freq e a.2;
        ∀ (δ : ℝ) (T0 Tt Ttt Tww B : L →L[ℂ] L),
          (∀ f : L, (fun a => F (T0 f) a) =ᵐ[ScalarModeMeasure]
            fun a => (q a : ℂ)⁻¹ * F f a) →
          (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
            fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) →
          (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
            fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) →
          (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
            fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) →
          (∀ f : L, (fun a => F (B f) a) =ᵐ[ScalarModeMeasure]
            fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
          let κ := normalShift δ e;
          let Bo := Tww - Ttt + ((2 * κ : ℝ) : ℂ) • Tt - ((κ ^ 2 : ℝ) : ℂ) • T0;
          let ψ : ℝ → ℝ := fun t => Real.smoothTransition (2 + t) * Real.smoothTransition (2 - t);
          let χ := fun (n : ℕ) (t : ℝ) => ψ (t / ((n : ℝ) + 1));
          ∀ γ : ℝ, 0 < δ → δ < γ →
            (∀ j : ℕ, γ ≤ freq e j ∨ e = false ∧ freq e j = 0) →
            let σp := normalSymbol δ freq e;
            let σm := normalSymbol (-δ) freq e;
            ∃ C > (0 : ℝ), (∀ a, q a ≤ C * ‖σp a‖ ∧ q a ≤ C * ‖σm a‖) ∧
            ∃ (Ip Im : L →L[ℂ] L),
              Ip.comp B = ContinuousLinearMap.id ℂ L ∧ B.comp Ip = ContinuousLinearMap.id ℂ L ∧
              Im.comp Bo = ContinuousLinearMap.id ℂ L ∧ Bo.comp Im = ContinuousLinearMap.id ℂ L ∧
              Ip.adjoint = Im ∧ ‖Ip‖ ≤ C ∧ ‖Im‖ ≤ C ∧
              (∀ f : L, (fun a => F (Ip f) a) =ᵐ[ScalarModeMeasure]
                fun a => ((q a : ℂ) / σp a) * F f a) ∧
              (∀ f : L, (fun a => F (Im f) a) =ᵐ[ScalarModeMeasure]
                fun a => ((q a : ℂ) / σm a) * F f a) ∧
              let Rp := T0.comp Ip;
              let Rm := T0.comp Im;
              (∀ f : L, (fun a => F (Rp f) a) =ᵐ[ScalarModeMeasure]
                fun a => (σp a)⁻¹ * F f a) ∧
              (∀ f : L, (fun a => F (Rm f) a) =ᵐ[ScalarModeMeasure]
                fun a => (σm a)⁻¹ * F f a) ∧
              Rp.adjoint = Rm ∧ ‖Rp‖ ≤ C * ‖T0‖ ∧ ‖Rm‖ ≤ C * ‖T0‖ ∧
              ∃ M : ℕ → L →L[ℂ] L,
                (∀ n f, (fun t : ℝ => M n f t) =ᵐ[dt] fun t => (χ n t : ℂ) • f t) ∧
                (∀ n, (M n).adjoint = M n ∧ ‖M n‖ ≤ 1 ∧ IsCompactOperator ((M n).comp T0)) ∧
                let Cp := fun n => (M n).comp (Rp.comp (M n));
                let Cm := fun n => (M n).comp (Rm.comp (M n));
                (∀ n, (Cp n).adjoint = Cm n ∧ IsCompactOperator (Cp n) ∧ IsCompactOperator (Cm n)) ∧
                (∀ f : L,
                  Tendsto (fun n => Cp n f) atTop (𝓝 (Rp f)) ∧
                  Tendsto (fun n => Cm n f) atTop (𝓝 (Rm f))) ∧
                let timeSet : Set ℝ := Set.Ioi 1;
                let dtTail := dt.restrict timeSet;
                let Tail := Lp (α := ℝ) V 2 dtTail;
                let far := fun t : ℝ =>
                  Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2));
                ∀ (zeroExtend : Tail →ₗᵢ[ℂ] L),
                  (∀ g : Tail, (fun t : ℝ => zeroExtend g t) =ᵐ[dt]
                    timeSet.indicator (fun t => g t)) →
                  let J := zeroExtend.toContinuousLinearMap;
                  ∃ (readTail : L →L[ℂ] Tail) (Fout : L →L[ℂ] L),
                    readTail = J.adjoint ∧ readTail.comp J = ContinuousLinearMap.id ℂ Tail ∧
                    (∀ f : L, (fun t : ℝ => readTail f t) =ᵐ[dtTail] fun t => f t) ∧
                    (∀ f : L, (fun t : ℝ => J (readTail f) t) =ᵐ[dt]
                      timeSet.indicator (fun t => f t)) ∧
                    ‖J‖ ≤ 1 ∧ ‖readTail‖ ≤ 1 ∧
                    Fout.adjoint = Fout ∧ ‖Fout‖ ≤ 1 ∧
                    (∀ f : L, (fun t : ℝ => Fout f t) =ᵐ[dt] fun t => (far t : ℂ) • f t) ∧
                    J.comp (readTail.comp Fout) = Fout ∧
                    let transfer := fun (R : L →L[ℂ] L) => readTail.comp (Fout.comp (R.comp (Fout.comp J)));
                    let Pp := transfer Rp;
                    let Pm := transfer Rm;
                    let Ppn := fun n => transfer (Cp n);
                    let Pmn := fun n => transfer (Cm n);
                    Pp.adjoint = Pm ∧ ‖Pp‖ ≤ C * ‖T0‖ ∧ ‖Pm‖ ≤ C * ‖T0‖ ∧
                    (∀ n, (Ppn n).adjoint = Pmn n ∧ IsCompactOperator (Ppn n) ∧ IsCompactOperator (Pmn n)) ∧
                    (∀ f : Tail, Tendsto (fun n => Ppn n f) atTop (𝓝 (Pp f)) ∧
                      Tendsto (fun n => Pmn n f) atTop (𝓝 (Pm f))) ∧
                    letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V;
                    ∀ (A : Type v) [NormedAddCommGroup A] [NormedSpace ℝ A]
                      (U : A ≃ₗᵢ[ℝ] Tail),
                      ∃ (Gp Gm : A →L[ℝ] A) (Gpn Gmn : ℕ → A →L[ℝ] A),
                        (∀ a : A, U (Gp a) = Pp (U a) ∧ U (Gm a) = Pm (U a)) ∧
                        (∀ n (a : A), U (Gpn n a) = Ppn n (U a) ∧
                          U (Gmn n a) = Pmn n (U a)) ∧
                        ‖Gp‖ ≤ C * ‖T0‖ ∧ ‖Gm‖ ≤ C * ‖T0‖ ∧
                        (∀ a b : A, inner ℂ (U (Gp a)) (U b) = inner ℂ (U a) (U (Gm b))) ∧
                        (∀ n, IsCompactOperator (Gpn n) ∧ IsCompactOperator (Gmn n) ∧
                          ∀ a b : A, inner ℂ (U (Gpn n a)) (U b) = inner ℂ (U a) (U (Gmn n b))) ∧
                        (∀ a : A, Tendsto (fun n => Gpn n a) atTop (𝓝 (Gp a)) ∧
                          Tendsto (fun n => Gmn n a) atTop (𝓝 (Gm a))) ∧
                        let body : ℝ → ℝ := fun t => Real.cos ((Real.pi / 2) * Real.smoothTransition (t - 2));
                        let ρ : ℝ → ℝ := fun t =>
                          Real.smoothTransition (2 * (t - 5/4)) * Real.smoothTransition (9/2 - t);
                        let Rhs := Fout.comp J;
                        ∃ (F1 F2 Z0 Z1 Z2 : L →L[ℂ] L),
                          (∀ f : L, (fun t : ℝ => F1 f t) =ᵐ[dt] fun t => ((deriv far t : ℝ) : ℂ) • f t) ∧
                          (∀ f : L, (fun t : ℝ => F2 f t) =ᵐ[dt] fun t => ((deriv (deriv far) t : ℝ) : ℂ) • f t) ∧
                          (∀ f : L, (fun t : ℝ => Z0 f t) =ᵐ[dt] fun t => (body t : ℂ) • f t) ∧
                          (∀ f : L, (fun t : ℝ => Z1 f t) =ᵐ[dt] fun t => ((deriv body t : ℝ) : ℂ) • f t) ∧
                          (∀ f : L, (fun t : ℝ => Z2 f t) =ᵐ[dt] fun t => ((deriv (deriv body) t : ℝ) : ℂ) • f t) ∧
                          ∃ (Vp Vm Dp Dm : Tail →L[ℂ] Tail),
                            IsCompactOperator Vp ∧ IsCompactOperator Vm ∧ IsCompactOperator Dp ∧ IsCompactOperator Dm ∧
                            (∀ f : Tail, (fun t : ℝ => J (Vp f) t) =ᵐ[dt] fun t => (ρ t : ℂ) • J (Pp f) t) ∧
                            (∀ f : Tail, (fun t : ℝ => J (Vm f) t) =ᵐ[dt] fun t => (ρ t : ℂ) • J (Pm f) t) ∧
                            (∀ f : Tail, (fun t : ℝ => J (Dp f) t) =ᵐ[dt]
                              fun t => ((ρ t * far t : ℝ) : ℂ) • Tt (Ip (Rhs f)) t +
                                ((deriv (fun r : ℝ => ρ r * far r) t : ℝ) : ℂ) • Rp (Rhs f) t) ∧
                            (∀ f : Tail, (fun t : ℝ => J (Dm f) t) =ᵐ[dt]
                              fun t => ((ρ t * far t : ℝ) : ℂ) • Tt (Im (Rhs f)) t +
                                ((deriv (fun r : ℝ => ρ r * far r) t : ℝ) : ℂ) • Rm (Rhs f) t) ∧
                            let Eplus := readTail.comp
                              ((((-2 : ℂ) • F1).comp (Tt.comp Ip) -
                                (F2 + ((2 * κ : ℝ) : ℂ) • F1).comp Rp).comp Rhs);
                            let Eminus := readTail.comp
                              ((((-2 : ℂ) • F1).comp (Tt.comp Im) -
                                (F2 - ((2 * κ : ℝ) : ℂ) • F1).comp Rm).comp Rhs);
                            let Hplus := readTail.comp
                              (((-2 : ℂ) • Z1).comp (J.comp Dp) -
                                (Z2 + ((2 * κ : ℝ) : ℂ) • Z1).comp (J.comp Vp));
                            let Hminus := readTail.comp
                              (((-2 : ℂ) • Z1).comp (J.comp Dm) -
                                (Z2 - ((2 * κ : ℝ) : ℂ) • Z1).comp (J.comp Vm));
                            let C0 := readTail.comp (Fout.comp Rhs);
                            let Z := readTail.comp (Z0.comp J);
                            IsCompactOperator Eplus ∧ IsCompactOperator Eminus ∧
                            IsCompactOperator Hplus ∧ IsCompactOperator Hminus ∧
                            (∀ f : Tail, (fun t : ℝ => C0 f t) =ᵐ[dtTail] fun t => ((far t ^ 2 : ℝ) : ℂ) • f t) ∧
                            (∀ f : Tail, (fun t : ℝ => Z f t) =ᵐ[dtTail] fun t => (body t : ℂ) • f t) ∧
                            ∃ (Wp Wm Wbp Wbm : Tail →L[ℂ] L),
                              T0.comp Wp = J.comp Pp ∧ T0.comp Wm = J.comp Pm ∧
                              B.comp Wp = J.comp (C0 + Eplus) ∧ Bo.comp Wm = J.comp (C0 + Eminus) ∧
                              T0.comp Wbp = J.comp (Z.comp Pp) ∧ T0.comp Wbm = J.comp (Z.comp Pm) ∧
                              B.comp Wbp = J.comp (Z.comp (C0 + Eplus) + Hplus) ∧
                              Bo.comp Wbm = J.comp (Z.comp (C0 + Eminus) + Hminus) ∧
                              ∃ (Ep Em Hp Hm : A →L[ℝ] A),
                                IsCompactOperator Ep ∧ IsCompactOperator Em ∧
                                IsCompactOperator Hp ∧ IsCompactOperator Hm ∧
                                (∀ a : A, U (Ep a) = Eplus (U a) ∧ U (Em a) = Eminus (U a) ∧
                                  U (Hp a) = Hplus (U a) ∧ U (Hm a) = Hminus (U a)) ∧
                                let Kfp := ((-2 : ℂ) • F1).comp Tt -
                                  (F2 + ((2 * κ : ℝ) : ℂ) • F1).comp T0;
                                let Kfm := ((-2 : ℂ) • F1).comp Tt -
                                  (F2 - ((2 * κ : ℝ) : ℂ) • F1).comp T0;
                                let Kbp := ((-2 : ℂ) • Z1).comp Tt -
                                  (Z2 + ((2 * κ : ℝ) : ℂ) • Z1).comp T0;
                                let Kbm := ((-2 : ℂ) • Z1).comp Tt -
                                  (Z2 - ((2 * κ : ℝ) : ℂ) • Z1).comp T0;
                                IsCompactOperator Kfp ∧ IsCompactOperator Kfm ∧
                                IsCompactOperator Kbp ∧ IsCompactOperator Kbm ∧
                                ∃ (Gfar Gbody : L →L[ℂ] L),
                                  T0.comp Gfar = Fout.comp T0 ∧ T0.comp Gbody = Z0.comp T0 ∧
                                  B.comp Gfar = Fout.comp B + Kfp ∧
                                  Bo.comp Gfar = Fout.comp Bo + Kfm ∧
                                  B.comp Gbody = Z0.comp B + Kbp ∧
                                  Bo.comp Gbody = Z0.comp Bo + Kbm ∧
                                  let Gsq := Gfar.comp Gfar;
                                  let Gover := Gbody.comp Gsq;
                                  (∀ f : L, (fun t : ℝ => T0 (Gsq f) t) =ᵐ[dt]
                                    fun t => ((far t ^ 2 : ℝ) : ℂ) • T0 f t) ∧
                                  (∀ f : L, (fun t : ℝ => T0 (Gover f) t) =ᵐ[dt]
                                    fun t => ((body t * far t ^ 2 : ℝ) : ℂ) • T0 f t) ∧
                                  Wbp = Gbody.comp Wp ∧ Wbm = Gbody.comp Wm ∧
                                  let LpDef := Gfar.comp (Ip.comp Kfp);
                                  let LmDef := Gfar.comp (Im.comp Kfm);
                                  let LbpDef := Gbody.comp LpDef;
                                  let LbmDef := Gbody.comp LmDef;
                                  Gsq - Wp.comp (readTail.comp B) = LpDef ∧
                                  Gsq - Wm.comp (readTail.comp Bo) = LmDef ∧
                                  Gover - Wbp.comp (readTail.comp B) = LbpDef ∧
                                  Gover - Wbm.comp (readTail.comp Bo) = LbmDef ∧
                                  IsCompactOperator LpDef ∧ IsCompactOperator LmDef ∧
                                  IsCompactOperator LbpDef ∧ IsCompactOperator LbmDef ∧
                                  let Ftail := J.comp readTail;
                                  ∃ D : Submodule ℂ L,
                                    IsClosed (D : Set L) ∧
                                    (∀ w : L, w ∈ D ↔
                                      Ftail (T0 w) = T0 w ∧ Ftail (B w) = B w ∧ Ftail (Bo w) = Bo w) ∧
                                    ∃ (X Np Nm : D →L[ℂ] Tail),
                                      (∀ w : D, X w = readTail (T0 w.val) ∧
                                        Np w = readTail (B w.val) ∧ Nm w = readTail (Bo w.val)) ∧
                                      (∀ w : D, J (X w) = T0 w.val ∧
                                        J (Np w) = B w.val ∧ J (Nm w) = Bo w.val) ∧
                                      Function.Injective X ∧
                                      (∀ w : D, ‖w‖ ≤ C * ‖Np w‖ ∧ ‖w‖ ≤ C * ‖Nm w‖) ∧
                                      ∃ (NpTail NmTail : Tail →ₗ.[ℂ] Tail),
                                        IsClosed (NpTail.graph : Set (Tail × Tail)) ∧
                                        IsClosed (NmTail.graph : Set (Tail × Tail)) ∧
                                        (∀ x y : Tail, (x,y) ∈ NpTail.graph ↔
                                          ∃ w : D, X w = x ∧ Np w = y) ∧
                                        (∀ x y : Tail, (x,y) ∈ NmTail.graph ↔
                                          ∃ w : D, X w = x ∧ Nm w = y) ∧
                                        ∃ (GfD GbD : D →L[ℂ] D) (WpD WmD WbpD WbmD : Tail →L[ℂ] D),
                                          (∀ w : D, (GfD w).val = Gfar w.val ∧
                                            (GbD w).val = Gbody w.val) ∧
                                          (∀ f : Tail, (WpD f).val = Wp f ∧ (WmD f).val = Wm f ∧
                                            (WbpD f).val = Wbp f ∧ (WbmD f).val = Wbm f) ∧
                                          X.comp WpD = Pp ∧ X.comp WmD = Pm ∧
                                          X.comp WbpD = Z.comp Pp ∧ X.comp WbmD = Z.comp Pm ∧
                                          Np.comp WpD = C0 + Eplus ∧ Nm.comp WmD = C0 + Eminus ∧
                                          Np.comp WbpD = Z.comp (C0 + Eplus) + Hplus ∧
                                          Nm.comp WbmD = Z.comp (C0 + Eminus) + Hminus ∧
                                          let SqD := GfD.comp GfD;
                                          let OverD := GbD.comp SqD;
                                          ∃ (EpD EmD EbpD EbmD : D →L[ℂ] D),
                                            (∀ w : D, (EpD w).val = LpDef w.val ∧
                                              (EmD w).val = LmDef w.val ∧
                                              (EbpD w).val = LbpDef w.val ∧
                                              (EbmD w).val = LbmDef w.val) ∧
                                            SqD - WpD.comp Np = EpD ∧ SqD - WmD.comp Nm = EmD ∧
                                            OverD - WbpD.comp Np = EbpD ∧ OverD - WbmD.comp Nm = EbmD ∧
                                            IsCompactOperator EpD ∧ IsCompactOperator EmD ∧
                                            IsCompactOperator EbpD ∧ IsCompactOperator EbmD := by
  intro V _ _ _ b freq e TB hTB hfreq hfinite
  intro dt L F q τ ang
  intro δ T0 Tt Ttt Tww B hT0 hTt hTtt hTww hB
  intro κ Bo ψ χ γ hδ hδγ hgap σp σm
  have parent :=
    OriginalASDPhysicalEndPatchHasItsExactCompactLeftGraphDefects.the_same_physical_end_patch_has_both_exact_left_graph_defects
      V b freq e TB hTB hfreq hfinite δ T0 Tt Ttt Tww B hT0 hTt hTtt hTww hB γ hδ hδγ hgap
  rcases parent with ⟨C, hC, hsymbol, Ip, Im, hIpL, hIpR, hImL, hImR, hIadj, hIpNorm, hImNorm,
    hIpValues, hImValues, hRpValues, hRmValues, hRadj, hRpNorm, hRmNorm, M, hMValues, hMNorm,
    hCCompact, hCLimit, hTail⟩
  refine ⟨C, hC, hsymbol, Ip, Im, hIpL, hIpR, hImL, hImR, hIadj, hIpNorm, hImNorm,
    hIpValues, hImValues, hRpValues, hRmValues, hRadj, hRpNorm, hRmNorm, M, hMValues, hMNorm,
    hCCompact, hCLimit, ?_⟩
  intro timeSet dtTail Tail far zeroExtend hZero J
  rcases hTail zeroExtend hZero with ⟨readTail, Fout, hAdjJ, hRJ, hRead, hProj, hJNorm, hReadNorm,
    hFarAdj, hFarNorm, hFarValue, hJFar, hPadj, hPpNorm, hPmNorm, hPCompact, hPLimit, hReal⟩
  refine ⟨readTail, Fout, hAdjJ, hRJ, hRead, hProj, hJNorm, hReadNorm, hFarAdj, hFarNorm,
    hFarValue, hJFar, hPadj, hPpNorm, hPmNorm, hPCompact, hPLimit, ?_⟩
  intro A instA instAReal U
  rcases @hReal A instA instAReal U with ⟨Gp, Gm, Gpn, Gmn, hGValue, hGnValue, hGpNorm, hGmNorm,
    hGInner, hGCompact, hGLimit, hCutoffs⟩
  refine ⟨Gp, Gm, Gpn, Gmn, hGValue, hGnValue, hGpNorm, hGmNorm, hGInner, hGCompact, hGLimit, ?_⟩
  intro body ρ Rhs
  rcases hCutoffs with ⟨F1, F2, Z0, Z1, Z2, hF1Value, hF2Value, hZ0Value, hZ1Value, hZ2Value,
    hOverlap⟩
  refine ⟨F1, F2, Z0, Z1, Z2, hF1Value, hF2Value, hZ0Value, hZ1Value, hZ2Value, ?_⟩
  rcases hOverlap with ⟨Vp, Vm, Dp, Dm, hVpCompact, hVmCompact, hDpCompact, hDmCompact,
    hVpValue, hVmValue, hDpValue, hDmValue, hRight⟩
  refine ⟨Vp, Vm, Dp, Dm, hVpCompact, hVmCompact, hDpCompact, hDmCompact,
    hVpValue, hVmValue, hDpValue, hDmValue, ?_⟩
  rcases hRight with ⟨hEplus, hEminus, hHplus, hHminus, hC0Value, hZValue, hParametrices⟩
  refine ⟨hEplus, hEminus, hHplus, hHminus, hC0Value, hZValue, ?_⟩
  rcases hParametrices with ⟨Wp, Wm, Wbp, Wbm, hTWp, hTWm, hBWp, hBoWm,
    hTWbp, hTWbm, hBWbp, hBoWbm, hRealDefects⟩
  refine ⟨Wp, Wm, Wbp, Wbm, hTWp, hTWm, hBWp, hBoWm, hTWbp, hTWbm, hBWbp, hBoWbm, ?_⟩
  rcases hRealDefects with ⟨Ep, Em, Hp, Hm, hEpCompact, hEmCompact, hHpCompact,
    hHmCompact, hEHValue, hCommutators⟩
  refine ⟨Ep, Em, Hp, Hm, hEpCompact, hEmCompact, hHpCompact, hHmCompact, hEHValue, ?_⟩
  rcases hCommutators with ⟨hKfpCompact, hKfmCompact, hKbpCompact, hKbmCompact, hGraphCuts⟩
  refine ⟨hKfpCompact, hKfmCompact, hKbpCompact, hKbmCompact, ?_⟩
  rcases hGraphCuts with ⟨Gfar, Gbody, hTFar, hTBody, hBFar, hBoFar, hBBody, hBoBody,
    hSqValue, hOverValue, hWbp, hWbm, hLeft⟩
  refine ⟨Gfar, Gbody, hTFar, hTBody, hBFar, hBoFar, hBBody, hBoBody,
    hSqValue, hOverValue, hWbp, hWbm, ?_⟩
  rcases hLeft with ⟨hLeftp, hLeftm, hLeftbp, hLeftbm, hLeftpCompact, hLeftmCompact,
    hLeftbpCompact, hLeftbmCompact⟩
  refine ⟨hLeftp, hLeftm, hLeftbp, hLeftbm, hLeftpCompact, hLeftmCompact,
    hLeftbpCompact, hLeftbmCompact, ?_⟩
  let Ftail := J.comp readTail

  let D := tailDomain Ftail T0 B Bo
  have hMem := mem_tailDomain Ftail T0 B Bo
  have hTinj : Function.Injective T0 := by
    intro x y hxy
    apply F.injective
    apply Lp.ext
    filter_upwards [hT0 x, hT0 y] with a hx hy
    have h : F (T0 x) a = F (T0 y) a := by rw [hxy]
    rw [hx, hy] at h
    have hq : 0 < q a := by
      change 0 < 1 + normalTimeFrequency a ^ 2 + freq e a.2 ^ 2
      positivity
    exact mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne')) h
  have hOffTail (t : ℝ) (ht : t ∉ timeSet) : t < 2 := by
    exact lt_of_le_of_lt (le_of_not_gt ht) (by norm_num)
  have hFarZero (t : ℝ) (ht : t < 2) : far t = 0 := by
    change Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2)) = 0
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht.le), mul_zero, Real.sin_zero]
  have hBodyOne (t : ℝ) (ht : t < 2) : body t = 1 := by
    change Real.cos ((Real.pi / 2) * Real.smoothTransition (t - 2)) = 1
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht.le), mul_zero, Real.cos_zero]
  have hFarDer := local_constant_derivatives far 0 hFarZero
  have hBodyDer := local_constant_derivatives body 1 hBodyOne
  have hFarFixed (w : L) : Ftail (Fout w) = Fout w :=
    multiplier_fixed timeSet Ftail Fout hProj far hFarValue w
      (Or.inr fun t ht => hFarZero t (hOffTail t ht))
  have hF1Fixed (w : L) : Ftail (F1 w) = F1 w :=
    multiplier_fixed timeSet Ftail F1 hProj (deriv far) hF1Value w
      (Or.inr fun t ht => (hFarDer t (hOffTail t ht)).1)
  have hF2Fixed (w : L) : Ftail (F2 w) = F2 w :=
    multiplier_fixed timeSet Ftail F2 hProj (deriv (deriv far)) hF2Value w
      (Or.inr fun t ht => (hFarDer t (hOffTail t ht)).2)
  have hZ0Fixed (w : L) (hw : Ftail w = w) : Ftail (Z0 w) = Z0 w :=
    multiplier_fixed timeSet Ftail Z0 hProj body hZ0Value w (Or.inl hw)
  have hZ1Fixed (w : L) : Ftail (Z1 w) = Z1 w :=
    multiplier_fixed timeSet Ftail Z1 hProj (deriv body) hZ1Value w
      (Or.inr fun t ht => (hBodyDer t (hOffTail t ht)).1)
  have hZ2Fixed (w : L) : Ftail (Z2 w) = Z2 w :=
    multiplier_fixed timeSet Ftail Z2 hProj (deriv (deriv body)) hZ2Value w
      (Or.inr fun t ht => (hBodyDer t (hOffTail t ht)).2)

  -- The far cutoff takes every parameter into the common domain.
  have hFarD (w : L) : Gfar w ∈ D := by
    refine (hMem _).2 ⟨?_, ?_, ?_⟩
    · rw [show T0 (Gfar w) = Fout (T0 w) from DFunLike.congr_fun hTFar w]
      exact hFarFixed _
    · rw [show B (Gfar w) = (Fout.comp B) w +
          (((-2 : ℂ) • F1).comp Tt - (F2 + ((2 * κ : ℝ) : ℂ) • F1).comp T0) w
          from DFunLike.congr_fun hBFar w]
      simp only [ContinuousLinearMap.comp_apply, sub_apply,
        add_apply, ContinuousLinearMap.smul_apply,
        map_add, map_sub, map_smul, hFarFixed, hF1Fixed, hF2Fixed]
    · rw [show Bo (Gfar w) = (Fout.comp Bo) w +
          (((-2 : ℂ) • F1).comp Tt - (F2 - ((2 * κ : ℝ) : ℂ) • F1).comp T0) w
          from DFunLike.congr_fun hBoFar w]
      simp only [ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.smul_apply, map_add, map_sub, map_smul, hFarFixed, hF1Fixed, hF2Fixed]

  have hBodyD (w : D) : Gbody w.val ∈ D := by
    have ⟨ht, hp, hm⟩ := (hMem w.val).1 w.property
    refine (hMem _).2 ⟨?_, ?_, ?_⟩
    · rw [show T0 (Gbody w.val) = Z0 (T0 w.val) from DFunLike.congr_fun hTBody w.val]
      exact hZ0Fixed _ ht
    · rw [show B (Gbody w.val) = (Z0.comp B) w.val +
          (((-2 : ℂ) • Z1).comp Tt - (Z2 + ((2 * κ : ℝ) : ℂ) • Z1).comp T0) w.val
          from DFunLike.congr_fun hBBody w.val]
      simp only [ContinuousLinearMap.comp_apply, sub_apply,
        add_apply, ContinuousLinearMap.smul_apply,
        map_add, map_sub, map_smul, hZ0Fixed _ hp, hZ1Fixed, hZ2Fixed]
    · rw [show Bo (Gbody w.val) = (Z0.comp Bo) w.val +
          (((-2 : ℂ) • Z1).comp Tt - (Z2 - ((2 * κ : ℝ) : ℂ) • Z1).comp T0) w.val
          from DFunLike.congr_fun hBoBody w.val]
      simp only [ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.smul_apply, map_add, map_sub, map_smul, hZ0Fixed _ hm, hZ1Fixed, hZ2Fixed]

  -- Injectivity of the Fourier value map identifies the actual inverse witnesses.
  have hWpD (f : Tail) : Wp f ∈ D := by
    have h : Wp f = Gfar (Ip (Rhs f)) := by
      apply hTinj
      calc
        T0 (Wp f) = J (readTail (Fout (T0 (Ip (Rhs f))))) := DFunLike.congr_fun hTWp f
        _ = Fout (T0 (Ip (Rhs f))) := DFunLike.congr_fun hJFar _
        _ = T0 (Gfar (Ip (Rhs f))) := (DFunLike.congr_fun hTFar _).symm
    rw [h]
    exact hFarD _
  have hWmD (f : Tail) : Wm f ∈ D := by
    have h : Wm f = Gfar (Im (Rhs f)) := by
      apply hTinj
      calc
        T0 (Wm f) = J (readTail (Fout (T0 (Im (Rhs f))))) := DFunLike.congr_fun hTWm f
        _ = Fout (T0 (Im (Rhs f))) := DFunLike.congr_fun hJFar _
        _ = T0 (Gfar (Im (Rhs f))) := (DFunLike.congr_fun hTFar _).symm
    rw [h]
    exact hFarD _
  have hWbpD (f : Tail) : Wbp f ∈ D := by
    rw [hWbp]
    exact hBodyD ⟨Wp f, hWpD f⟩
  have hWbmD (f : Tail) : Wbm f ∈ D := by
    rw [hWbm]
    exact hBodyD ⟨Wm f, hWmD f⟩

  exact restrict_tail_parametrices C zeroExtend readTail T0 B Bo Ip Im Gfar Gbody
    Wp Wm Wbp Wbm _ _ _ _ _ _ _ _ _ _ _ _ hRJ hTinj hIpL hImL hIpNorm hImNorm
    hFarD hBodyD hWpD hWmD hWbpD hWbmD hTWp hTWm hTWbp hTWbm hBWp hBoWm hBWbp hBoWbm
    hLeftp hLeftm hLeftbp hLeftbm hLeftpCompact hLeftmCompact hLeftbpCompact hLeftbmCompact

end KnotHolonomy.ProofExecution20261113.OriginalASDExactEndParametricesActOnTheirSameClosedTailGraph
