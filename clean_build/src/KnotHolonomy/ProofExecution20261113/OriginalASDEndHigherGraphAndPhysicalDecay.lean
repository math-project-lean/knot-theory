import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Handoff20261011 ActualTargetBirthInputs TargetConvention KnotHolonomy.Dots.Development SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection FlatCorrespondence SingularAnalysis SingularAnalysis.FixedCone FixedConeBridge FixedConeFamilyBridge KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113 ChernSimonsFunctional SourceMarkedFamilyAlignment SourceGenericRealTimeInverse Task0606TimeConvolution
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay

attribute [local instance] KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

def original_rc_shifted_cylinder_has_all_finite_graph_inversesExpected : Prop :=
∀ (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hnu : 0 < (n : ℝ))
  (_hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
    (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
  (z₀ : Circle) (lambda : birthTargetResidueInterval m),
  birthTargetLowerResidue m < lambda.val →
  let K := SourceMarkedFamilyAlignment.sourceRepresentative m
  let E := H K (n : ℝ)
  let A := fun s : Bool => if s then
    SourceOriginalCollarGaugeNormalization.residueB m hm lambda
    else SourceOriginalCollarGaugeNormalization.referenceB m hm lambda.val
  let T := fun s : Bool =>
    minimalHessian K hnu z₀ (A s).form (A s).mem_su2 (A s).smooth
  let L := TimeL2 E
  ∃ eta : ℝ, 0 < eta ∧
  ∀ (δ : ℝ), 0 < δ → δ < eta / 2 →
  ∀ (s : Bool) (σ : ℝ), (σ = 1 ∨ σ = -1) →
  let shift := if s then (0 : ℝ) else -δ
  let gap := if s then eta else δ
  ∀ a : ℝ, |a| < gap →
  let Words := fun k : ℕ => Σ i : Fin (k + 1), Fin (k + 1 - i.val)
  let W := fun k : ℕ => PiLp 2 (fun _ : Words k => L)
  let idx := fun (k i j : ℕ) (h : i + j ≤ k) =>
    (⟨⟨i, by omega⟩, ⟨j, by change j < k + 1 - i; omega⟩⟩ : Words k)
  let jet := fun (k : ℕ) (w : W k) =>
    (∀ (i j : ℕ) (h : i + 1 + j ≤ k),
      Task0606GenericRegularity.WeakTimeDerivative E
        (WithLp.ofLp w (idx k i j (by omega))) (WithLp.ofLp w (idx k (i + 1) j h))) ∧
    (∀ (i j : ℕ) (h : i + (j + 1) ≤ k),
      ∀ᵐ r : ℝ ∂(volume : Measure ℝ),
        (WithLp.ofLp w (idx k i j (by omega)) r,
          WithLp.ofLp w (idx k i (j + 1) h) r) ∈ (T s).graph)
  ∃ S : ∀ k : ℕ, ClosedSubmodule ℝ (W k),
    (∀ k w, w ∈ (S k).toSubmodule ↔ jet k w) ∧
    ∃ (J : ∀ k : ℕ, S k →L[ℝ] L) (P : ∀ k : ℕ, S (k + 1) →L[ℝ] S k)
      (R : ∀ k : ℕ, S k →L[ℝ] S (k + 1)),
      (∀ k, Function.Injective (J k)) ∧
      (∀ k u, J k u = WithLp.ofLp (u : W k) (idx k 0 0 (by omega))) ∧
      (∀ k (u : S (k + 1)) i j (h : i + j ≤ k),
        WithLp.ofLp (P k u : W k) (idx k i j h) =
          σ • WithLp.ofLp (u : W (k + 1)) (idx (k + 1) (i + 1) j (by omega)) +
          WithLp.ofLp (u : W (k + 1)) (idx (k + 1) i (j + 1) (by omega)) +
          (shift - a) • WithLp.ofLp (u : W (k + 1)) (idx (k + 1) i j (by omega))) ∧
      (∀ k, (R k).comp (P k) = ContinuousLinearMap.id ℝ (S (k + 1)) ∧
        (P k).comp (R k) = ContinuousLinearMap.id ℝ (S k)) ∧
      (∀ k, ∃ C > (0 : ℝ), ∀ (f : S k), ‖R k f‖ ≤ C * ‖f‖) ∧
      (∀ k (u : S 1) (f : S k), J 0 (P 0 u) = J k f →
        ∃ v : S (k + 1), J (k + 1) v = J 1 u)


def original_rc_normalized_half_cylinders_gain_exponential_graph_weightExpected : Prop :=
∀ (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hnu : 0 < (n : ℝ))
  (_hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
    (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
  (z₀ : Circle) (lambda : birthTargetResidueInterval m),
  birthTargetLowerResidue m < lambda.val →
  let K := SourceMarkedFamilyAlignment.sourceRepresentative m
  let E := H K (n : ℝ)
  let A := fun s : Bool => if s then
    SourceOriginalCollarGaugeNormalization.residueB m hm lambda
    else SourceOriginalCollarGaugeNormalization.referenceB m hm lambda.val
  let T := fun s : Bool =>
    minimalHessian K hnu z₀ (A s).form (A s).mem_su2 (A s).smooth
  let μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let L := Lp E 2 μ
  let Weak := fun (u v : L) =>
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioi (0 : ℝ) → ∀ b : E,
      (∫ r, deriv ψ r * inner ℝ b (u r) ∂μ) =
        -(∫ r, ψ r * inner ℝ b (v r) ∂μ)
  ∃ eta : ℝ, 0 < eta ∧
  ∀ (δ : ℝ), 0 < δ → δ < eta / 2 →
  ∀ (s : Bool) (σ : ℝ), (σ = 1 ∨ σ = -1) →
  let shift := if s then (0 : ℝ) else -δ
  let gap := if s then eta else δ
  ∀ (c : ℝ), 0 < c → c < gap →
  ∀ (V : ℝ → E →L[ℝ] E), AEStronglyMeasurable V μ →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ r : ℝ ∂μ, ‖V r‖ ≤ M) →
    (∀ ε : ℝ, 0 < ε → ∃ R > (0 : ℝ),
      ∀ᵐ r : ℝ ∂μ, R ≤ r → ‖V r‖ ≤ ε) →
  ∃ C : ℝ, 0 < C ∧
    ∀ (u ut uw f fw : L),
    Weak u ut → (∀ᵐ r : ℝ ∂μ, (u r,uw r) ∈ (T s).graph) →
    (∀ᵐ r : ℝ ∂μ, σ • ut r + uw r + shift • u r + V r (u r) = f r) →
    (∀ᵐ r : ℝ ∂μ, fw r = Real.exp (c * r) • f r) →
    ∃ (v vt vw : L), Weak v vt ∧ (∀ᵐ r : ℝ ∂μ, (v r,vw r) ∈ (T s).graph) ∧
      (∀ᵐ r : ℝ ∂μ, v r = Real.exp (c * r) • u r ∧
        vt r = Real.exp (c * r) • (ut r + c • u r) ∧
        vw r = Real.exp (c * r) • uw r) ∧
      ‖v‖ + ‖vt‖ + ‖vw‖ ≤ C * (‖u‖ + ‖ut‖ + ‖uw‖ + ‖fw‖)


def original_rc_physical_dual_has_reference_cartan_limit_and_decaying_remainderExpected : Prop :=
∀ (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hnu : 0 < (n : ℝ))
  (_hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
    (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
  (z₀ : Circle) (lambda : birthTargetResidueInterval m),
  birthTargetLowerResidue m < lambda.val →
  let K := SourceMarkedFamilyAlignment.sourceRepresentative m
  let E := H K (n : ℝ)
  let A := fun s : Bool => if s then
    SourceOriginalCollarGaugeNormalization.residueB m hm lambda
    else SourceOriginalCollarGaugeNormalization.referenceB m hm lambda.val
  let T := fun s : Bool =>
    minimalHessian K hnu z₀ (A s).form (A s).mem_su2 (A s).smooth
  let μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let L := Lp E 2 μ
  let cartan := referenceStabilizerH K hnu z₀
  let Weak := fun (u v : L) =>
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioi (0 : ℝ) → ∀ b : E,
      (∫ r, deriv ψ r * inner ℝ b (u r) ∂μ) =
        -(∫ r, ψ r * inner ℝ b (v r) ∂μ)
  ∃ eta : ℝ, 0 < eta ∧
  ∀ (δ : ℝ), 0 < δ → δ < eta / 4 →
  ∀ (s : Bool) (σ : ℝ), (σ = 1 ∨ σ = -1) →
  let d := if s then (0 : ℝ) else δ
  ∀ (ρ M : ℝ), δ < ρ → 0 ≤ M →
  ∀ (V : ℝ → E →L[ℝ] E), AEStronglyMeasurable V μ →
    (∀ᵐ r : ℝ ∂μ, ‖V r‖ ≤ M * Real.exp (-ρ * r)) →
  ∀ (u ut uw : L), Weak u ut → (∀ᵐ r : ℝ ∂μ, (u r,uw r) ∈ (T s).graph) →
    (∀ᵐ r : ℝ ∂μ, σ • ut r + uw r + (σ * d) • u r + V r (u r) = 0) →
  ∃ (α : ℝ) (q : ℝ → E), (s = true → α = 0) ∧
    (∀ᵐ r : ℝ ∂μ, q r = Real.exp (d * r) • u r) ∧
    (s = false → ∃ b : ℝ → ℝ, ContinuousOn b (Ioi (0 : ℝ)) ∧
      (∀ᵐ r : ℝ ∂μ, b r = inner ℝ cartan (q r) / ‖cartan‖ ^ 2) ∧
      Tendsto b atTop (𝓝 α)) ∧
    ∀ c : ℝ, 0 < c → c < min (eta / 2) (ρ - d) →
      ∃ (v vt vw : L), Weak v vt ∧ (∀ᵐ r : ℝ ∂μ, (v r,vw r) ∈ (T s).graph) ∧
        (∀ᵐ r : ℝ ∂μ, let rem := q r - α • cartan
          v r = Real.exp (c * r) • rem ∧
          vt r = Real.exp (c * r) •
            (Real.exp (d * r) • (ut r + d • u r) + c • rem) ∧
          vw r = Real.exp ((c + d) * r) • uw r)


open OriginalASDEndHessianCylinderParametrix
open scoped SchwartzMap

private def mark (s : String) : IO Unit := do
  let now ← IO.monoMsNow
  IO.FS.withFile "AGY22_BOUNDARIES.log" .append fun f => do
    f.putStrLn s!"{now}: {s}: NOT_PASS"
    f.flush

run_cmd mark "JET_FOUNDATION_BEGIN"

section Jets
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

abbrev JetWords (k : ℕ) := Σ i : Fin (k + 1), Fin (k + 1 - i.val)
abbrev JetArray (k : ℕ) := PiLp 2 (fun _ : JetWords k => TimeL2 E)

def jetIdx (k i j : ℕ) (h : i + j ≤ k) : JetWords k :=
  ⟨⟨i, by omega⟩, ⟨j, by change j < k + 1 - i; omega⟩⟩

def jetEval (k i j : ℕ) (h : i + j ≤ k) : JetArray E k →L[ℝ] TimeL2 E :=
  PiLp.proj 2 (fun _ : JetWords k => TimeL2 E) (jetIdx k i j h)

def IsJet (T : E →ₗ.[ℝ] E) (k : ℕ) (w : JetArray E k) : Prop :=
  (∀ (i j : ℕ) (h : i + 1 + j ≤ k),
    Task0606GenericRegularity.WeakTimeDerivative E
      (w (jetIdx k i j (by omega))) (w (jetIdx k (i + 1) j h))) ∧
  (∀ (i j : ℕ) (h : i + (j + 1) ≤ k),
    ∀ᵐ r : ℝ ∂(volume : Measure ℝ),
      (w (jetIdx k i j (by omega)) r, w (jetIdx k i (j + 1) h) r) ∈ T.graph)

/-- The actual closed first graph supplies continuous constraints for every
finite mixed jet. No regularity or closedness supplier is added to the contract. -/
def jetSpace
    (G : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E)) (k : ℕ) :
    ClosedSubmodule ℝ (JetArray E k) :=
  (⨅ (i : ℕ) (j : ℕ) (h : i + 1 + j ≤ k),
    (Task0606GenericRegularity.weakTimeSubmodule E).comap
      ((jetEval E k i j (by omega)).prod (jetEval E k (i + 1) j h))) ⊓
  (⨅ (i : ℕ) (j : ℕ) (h : i + (j + 1) ≤ k),
    G.comap ((jetEval E k i j (by omega)).prod (jetEval E k i (j + 1) h)))

theorem mem_jetSpace_iff (T : E →ₗ.[ℝ] E)
    (G : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E))
    (hG : ∀ p : TimeL2 E × TimeL2 E, p ∈ G ↔
      ∀ᵐ r : ℝ ∂(volume : Measure ℝ), (p.1 r, p.2 r) ∈ T.graph)
    (k : ℕ) (w : JetArray E k) :
    w ∈ jetSpace E G k ↔ IsJet E T k w := by
  simp only [jetSpace, ClosedSubmodule.mem_inf, ClosedSubmodule.mem_iInf,
    ClosedSubmodule.mem_comap, ContinuousLinearMap.prod_apply,
    Task0606GenericRegularity.mem_weakTimeSubmodule_iff, hG]
  rfl

theorem spatial_graph_zero_unique (T : E →ₗ.[ℝ] E) (v : TimeL2 E)
    (hv : ∀ᵐ r : ℝ ∂(volume : Measure ℝ), ((0 : TimeL2 E) r, v r) ∈ T.graph) : v = 0 := by
  apply Lp.ext
  filter_upwards [hv, Lp.coeFn_zero E 2 (volume : Measure ℝ)] with r hr hzero
  rw [hzero] at hr
  have hh : v r = 0 := by
    obtain ⟨u, hu, hv⟩ := T.mem_graph_iff.mp hr
    have hu0 : u = 0 := Subtype.ext hu
    simpa only [hu0, LinearPMap.map_zero] using hv.symm
  exact hh.trans hzero.symm

theorem jet_zero_of_base_zero (T : E →ₗ.[ℝ] E) (k : ℕ)
    (w : JetArray E k) (hw : IsJet E T k w)
    (hbase : w (jetIdx k 0 0 (by omega)) = 0) : w = 0 := by
  have hzero : ∀ (l : ℕ), ∀ (i j : ℕ) (h : i + j ≤ k), i + j = l →
      w (jetIdx k i j h) = 0 := by
    intro l
    induction l with
    | zero =>
      intro i j h hij
      have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst i; subst j
      exact hbase
    | succ l ih =>
      intro i j h hij
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j =>
          have hp := ih 0 j (by omega) (by omega)
          have hg := hw.2 0 j h
          rw [hp] at hg
          exact spatial_graph_zero_unique E T _ hg
      | succ i =>
        have hp := ih i j (by omega) (by omega)
        have ht := hw.1 i j (by omega)
        rw [hp] at ht
        exact Task0606GenericRegularity.weakTime_unique E ht
          ((Task0606GenericRegularity.mem_weakTimeSubmodule_iff E (0,0)).mp
            (Task0606GenericRegularity.weakTimeSubmodule E).zero_mem)
  apply PiLp.ext
  intro x
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := x
  change j < k + 1 - i at hj
  exact hzero (i+j) i j (by omega) rfl

def jetValue (G : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E)) (k : ℕ) :
    jetSpace E G k →L[ℝ] TimeL2 E :=
  (jetEval E k 0 0 (by omega)).comp (jetSpace E G k).toSubmodule.subtypeL

theorem jetValue_injective (T : E →ₗ.[ℝ] E)
    (G : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E))
    (hG : ∀ p : TimeL2 E × TimeL2 E, p ∈ G ↔
      ∀ᵐ r : ℝ ∂(volume : Measure ℝ), (p.1 r, p.2 r) ∈ T.graph)
    (k : ℕ) : Function.Injective (jetValue E G k) := by
  apply (jetValue E G k).ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro w hw
  change w = 0
  apply Subtype.ext
  apply jet_zero_of_base_zero E T k w.val
    ((mem_jetSpace_iff E T G hG k w.val).mp w.property)
  exact hw

/-- Closed L² spatial graph obtained from the actual bounded resolvent. -/
def spatialL2Graph (Q : E →L[ℝ] E) (b : ℝ) :
    ClosedSubmodule ℝ (TimeL2 E × TimeL2 E) :=
  let L := TimeL2 E
  let F : (L × L) →L[ℝ] L := ContinuousLinearMap.fst ℝ L L -
    (Q.compLpL 2 (volume : Measure ℝ)).comp
      (ContinuousLinearMap.snd ℝ L L + b • ContinuousLinearMap.fst ℝ L L)
  ⟨F.ker, F.isClosed_ker⟩

theorem mem_spatialL2Graph_iff (T : E →ₗ.[ℝ] E) (Q : E →L[ℝ] E) (b : ℝ)
    (hQ : ∀ f : E, (Q f, f - b • Q f) ∈ T.graph)
    (hleft : ∀ u v : E, (u,v) ∈ T.graph → Q (v + b • u) = u)
    (p : TimeL2 E × TimeL2 E) :
    p ∈ spatialL2Graph E Q b ↔
      ∀ᵐ r : ℝ ∂(volume : Measure ℝ), (p.1 r,p.2 r) ∈ T.graph := by
  let z := p.2 + b • p.1
  let q := (Q.compLpL 2 (volume : Measure ℝ)) z
  have he : p ∈ spatialL2Graph E Q b ↔ p.1 = q := sub_eq_zero
  rw [he, Lp.ext_iff]
  have hz : ∀ᵐ r : ℝ ∂(volume : Measure ℝ), z r = p.2 r + b • p.1 r := by
    filter_upwards [Lp.coeFn_add p.2 (b • p.1), Lp.coeFn_smul b p.1] with r ha hs
    exact ha.trans (congrArg (p.2 r + ·) hs)
  have hq : ∀ᵐ r : ℝ ∂(volume : Measure ℝ), q r = Q (z r) := Q.coeFn_compLpL z
  constructor
  · intro hu
    filter_upwards [hu,hz,hq] with r hr hzr hqr
    have hg := hQ (z r)
    have hQu : Q (z r) = p.1 r := hqr.symm.trans hr.symm
    rw [hQu,hzr] at hg
    simpa only [add_sub_cancel_right] using hg
  · intro hg
    filter_upwards [hg,hz,hq] with r hgr hzr hqr
    rw [hqr,hzr]
    exact (hleft _ _ hgr).symm

theorem constant_inverse_extra_shift (T : E →ₗ.[ℝ] E) (hAdj : T.adjoint = T)
    (σ b gap : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hb : EndSlotBounds E T b gap) (a : ℝ) (ha : |a| < gap) :
    ConstantEndInverse E T σ (b - a) (gap - |a|) := by
  have hpos : 0 < gap - |a| := sub_pos.mpr ha
  have hbound (u : T.domain) :
      (gap - |a|) * ‖(u : E)‖ ≤ ‖T u + (b - a) • (u : E)‖ := by
    have hid : T u + b • (u : E) =
        (T u + (b - a) • (u : E)) + a • (u : E) := by
      rw [sub_smul]
      abel
    have hh := norm_add_le (T u + (b-a) • (u : E)) (a • (u : E))
    rw [← hid, norm_smul, Real.norm_eq_abs] at hh
    nlinarith only [hb.2.1 u, hh]
  exact source_constant_end_inverse E T hAdj σ (b-a) (gap-|a|) hσ hpos hbound

theorem weakTime_map (Q : E →L[ℝ] E) (u v : TimeL2 E)
    (hu : Task0606GenericRegularity.WeakTimeDerivative E u v) :
    Task0606GenericRegularity.WeakTimeDerivative E
      ((Q.compLpL 2 (volume : Measure ℝ)) u)
      ((Q.compLpL 2 (volume : Measure ℝ)) v) := by
  intro φ hφ x
  have hl : (∫ t : ℝ, deriv (φ : ℝ → ℝ) t *
      inner ℝ (((Q.compLpL 2 (volume : Measure ℝ)) u) t) x) =
      (∫ t : ℝ, deriv (φ : ℝ → ℝ) t * inner ℝ (u t) (Q.adjoint x)) := by
    apply integral_congr_ae
    filter_upwards [Q.coeFn_compLpL u] with t ht
    rw [ht, ← Q.adjoint_inner_right]
  have hr : (∫ t : ℝ, (φ t) *
      inner ℝ (((Q.compLpL 2 (volume : Measure ℝ)) v) t) x) =
      (∫ t : ℝ, (φ t) * inner ℝ (v t) (Q.adjoint x)) := by
    apply integral_congr_ae
    filter_upwards [Q.coeFn_compLpL v] with t ht
    rw [ht, ← Q.adjoint_inner_right]
  rw [hl,hr]
  exact hu φ hφ (Q.adjoint x)

theorem spatial_graph_map_resolvent (T : E →ₗ.[ℝ] E) (Q : E →L[ℝ] E) (b : ℝ)
    (hQ : ∀ f : E, (Q f, f - b • Q f) ∈ T.graph)
    (hleft : ∀ u v : E, (u,v) ∈ T.graph → Q (v + b • u) = u)
    (u v : E) (huv : (u,v) ∈ T.graph) : (Q u,Q v) ∈ T.graph := by
  have h := hQ u
  have hid := hleft u v huv
  rw [map_add,map_smul] at hid
  have he : u - b • Q u = Q v := sub_eq_iff_eq_add.mpr hid.symm
  rwa [he] at h

theorem equation_map_resolvent (T : E →ₗ.[ℝ] E) (Q : E →L[ℝ] E) (b σ shift : ℝ)
    (hQ : ∀ f : E, (Q f, f - b • Q f) ∈ T.graph)
    (hleft : ∀ u v : E, (u,v) ∈ T.graph → Q (v + b • u) = u)
    (u ut uw f : TimeL2 E) (hu : ConstantEndEquation E T σ shift u ut uw f) :
    let QL := Q.compLpL 2 (volume : Measure ℝ)
    ConstantEndEquation E T σ shift (QL u) (QL ut) (QL uw) (QL f) := by
  dsimp only
  refine ⟨weakTime_map E Q u ut hu.1, ?_, ?_⟩
  · filter_upwards [hu.2.1,Q.coeFn_compLpL u,Q.coeFn_compLpL uw] with r hr hu hw
    rw [hu,hw]
    exact spatial_graph_map_resolvent E T Q b hQ hleft _ _ hr
  · rw [hu.2.2,map_add,map_add,map_smul,map_smul]

theorem inverse_commutes_resolvent (T : E →ₗ.[ℝ] E) (Q : E →L[ℝ] E) (b σ shift : ℝ)
    (hQ : ∀ f : E, (Q f, f - b • Q f) ∈ T.graph)
    (hleft : ∀ u v : E, (u,v) ∈ T.graph → Q (v + b • u) = u)
    (R : TimeL2 E →L[ℝ] (TimeL2 E × TimeL2 E × TimeL2 E))
    (hR : ∀ f, ConstantEndEquation E T σ shift (R f).1 (R f).2.1 (R f).2.2 f)
    (huniq : ∀ u ut uw f, ConstantEndEquation E T σ shift u ut uw f → R f = (u,ut,uw))
    (f : TimeL2 E) :
    let QL := Q.compLpL 2 (volume : Measure ℝ)
    R (QL f) = (QL (R f).1,QL (R f).2.1,QL (R f).2.2) := by
  exact huniq _ _ _ _ (equation_map_resolvent E T Q b σ shift hQ hleft _ _ _ _ (hR f))

theorem weakTime_translate (u v : TimeL2 E)
    (hu : Task0606GenericRegularity.WeakTimeDerivative E u v) (a : ℝ) :
    Task0606GenericRegularity.WeakTimeDerivative E (timeTranslate a u) (timeTranslate a v) := by
  intro φ hφ x
  let ψ : 𝓢(ℝ, ℝ) := SchwartzMap.compSubConstCLM ℝ (-a) φ
  have hψ : HasCompactSupport (ψ : ℝ → ℝ) := by
    have hc := hφ.comp_homeomorph (Homeomorph.addRight (-(-a)))
    change HasCompactSupport (fun t : ℝ => φ (t + -(-a))) at hc
    change HasCompactSupport (fun t : ℝ => φ (t - -a))
    simpa only [sub_eq_add_neg] using hc
  have hd (t : ℝ) : deriv (ψ : ℝ → ℝ) t = deriv (φ : ℝ → ℝ) (t+a) := by
    change deriv (fun y : ℝ => φ (y - -a)) t = _
    simpa only [sub_neg_eq_add] using
      (HasDerivAt.comp_sub_const t (-a) (φ.hasDerivAt (t - -a))).deriv
  have hl : (∫ t : ℝ, deriv (φ : ℝ → ℝ) t * inner ℝ (timeTranslate a u t) x) =
      ∫ t : ℝ, deriv (ψ : ℝ → ℝ) t * inner ℝ (u t) x := by
    calc
      _ = ∫ t : ℝ, deriv (φ : ℝ → ℝ) t * inner ℝ (u (t-a)) x := by
        apply integral_congr_ae
        filter_upwards [timeTranslate_ae a u] with t ht
        rw [ht]
      _ = ∫ t : ℝ, deriv (φ : ℝ → ℝ) (t+a) * inner ℝ (u t) x := by
        simpa only [add_sub_cancel_right] using
          (integral_add_right_eq_self (μ := (volume : Measure ℝ))
            (fun t : ℝ => deriv (φ : ℝ → ℝ) t * inner ℝ (u (t-a)) x) a).symm
      _ = _ := by simp only [hd]
  have hr : (∫ t : ℝ, φ t * inner ℝ (timeTranslate a v t) x) =
      ∫ t : ℝ, ψ t * inner ℝ (v t) x := by
    calc
      _ = ∫ t : ℝ, φ t * inner ℝ (v (t-a)) x := by
        apply integral_congr_ae
        filter_upwards [timeTranslate_ae a v] with t ht
        rw [ht]
      _ = ∫ t : ℝ, φ (t+a) * inner ℝ (v t) x := by
        simpa only [add_sub_cancel_right] using
          (integral_add_right_eq_self (μ := (volume : Measure ℝ))
            (fun t : ℝ => φ t * inner ℝ (v (t-a)) x) a).symm
      _ = _ := by
        change _ = ∫ t : ℝ, φ (t - -a) * inner ℝ (v t) x
        simp only [sub_neg_eq_add]
  rw [hl,hr]
  exact hu ψ hψ x

theorem equation_translate (T : E →ₗ.[ℝ] E) (σ shift : ℝ)
    (u ut uw f : TimeL2 E) (hu : ConstantEndEquation E T σ shift u ut uw f) (a : ℝ) :
    ConstantEndEquation E T σ shift
      (timeTranslate a u) (timeTranslate a ut) (timeTranslate a uw) (timeTranslate a f) := by
  refine ⟨weakTime_translate E u ut hu.1 a, ?_, ?_⟩
  · have hh := (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae hu.2.1
    filter_upwards [hh,timeTranslate_ae a u,timeTranslate_ae a uw] with r hr hu hw
    rwa [hu,hw]
  · change (timeTranslationL E a) f =
      σ • (timeTranslationL E a) ut + (timeTranslationL E a) uw + shift • (timeTranslationL E a) u
    rw [hu.2.2,map_add,map_add,map_smul,map_smul]

theorem inverse_commutes_translation (T : E →ₗ.[ℝ] E) (σ shift : ℝ)
    (R : TimeL2 E →L[ℝ] (TimeL2 E × TimeL2 E × TimeL2 E))
    (hR : ∀ f, ConstantEndEquation E T σ shift (R f).1 (R f).2.1 (R f).2.2 f)
    (huniq : ∀ u ut uw f, ConstantEndEquation E T σ shift u ut uw f → R f = (u,ut,uw))
    (a : ℝ) (f : TimeL2 E) :
    R (timeTranslate a f) =
      (timeTranslate a (R f).1,timeTranslate a (R f).2.1,timeTranslate a (R f).2.2) := by
  exact huniq _ _ _ _ (equation_translate E T σ shift _ _ _ _ (hR f) a)

/- Elementary compact-test IBP reused from the pinned GenericRegularity source. -/
private theorem classical_representatives_weak
    (U V : TimeL2 E) (f df : ℝ → E)
    (hU : U =ᵐ[volume] f) (hV : V =ᵐ[volume] df)
    (hf : ∀ t : ℝ, HasDerivAt f (df t) t) (hdf : Continuous df)
    (phi : 𝓢(ℝ, ℝ)) (hphi : HasCompactSupport (phi : ℝ → ℝ)) (h : E) :
    (∫ t : ℝ, deriv (phi : ℝ → ℝ) t * ⟪U t,h⟫_ℝ) =
      -(∫ t : ℝ, phi t * ⟪V t,h⟫_ℝ) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hpc : Continuous (deriv (phi : ℝ → ℝ)) :=
    (phi.smooth 1).continuous_deriv le_rfl
  have hq : Integrable (fun t : ℝ => phi t * ⟪f t,h⟫_ℝ) :=
    (phi.continuous.mul (hfc.inner continuous_const)).integrable_of_hasCompactSupport
      (by simpa only [Pi.mul_apply] using
        hphi.mul_right (f' := fun t => ⟪f t,h⟫_ℝ))
  have hi1 : Integrable (fun t : ℝ => deriv (phi : ℝ → ℝ) t * ⟪f t,h⟫_ℝ) :=
    (hpc.mul (hfc.inner continuous_const)).integrable_of_hasCompactSupport
      (by simpa only [Pi.mul_apply] using
        hphi.deriv.mul_right (f' := fun t => ⟪f t,h⟫_ℝ))
  have hi2 : Integrable (fun t : ℝ => phi t * ⟪df t,h⟫_ℝ) :=
    (phi.continuous.mul (hdf.inner continuous_const)).integrable_of_hasCompactSupport
      (by simpa only [Pi.mul_apply] using
        hphi.mul_right (f' := fun t => ⟪df t,h⟫_ℝ))
  have hqder (t : ℝ) :
      HasDerivAt (fun s : ℝ => phi s * ⟪f s,h⟫_ℝ)
        (deriv (phi : ℝ → ℝ) t * ⟪f t,h⟫_ℝ + phi t * ⟪df t,h⟫_ℝ) t := by
    have hi : HasDerivAt (fun s : ℝ => ⟪f s,h⟫_ℝ) ⟪df t,h⟫_ℝ t := by
      simpa only [inner_zero_right, zero_add] using
        (hf t).inner ℝ (hasDerivAt_const t h)
    exact (phi.hasDerivAt t).mul hi
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hqder (hi1.add hi2) hq
  have hsplit := integral_add hi1 hi2
  rw [hsplit] at hz
  have he := eq_neg_of_add_eq_zero_left hz
  calc
    _ = ∫ t : ℝ, deriv (phi : ℝ → ℝ) t * ⟪f t,h⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [hU] with t ht
      change U t = f t at ht
      rw [ht]
    _ = -(∫ t : ℝ, phi t * ⟪df t,h⟫_ℝ) := he
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hV] with t ht
      change V t = df t at ht
      rw [ht]



open Task0606MollifierFamily Task0606MollifiedGraph

theorem weakTime_orbitMean (u : TimeL2 E) (n : ℕ) :
    Task0606GenericRegularity.WeakTimeDerivative E
      (orbitMean (rho n) u) (orbitMean (deriv (rho n)) u) := by
  intro φ hφ x
  exact classical_representatives_weak E
    (orbitMean (rho n) u) (orbitMean (deriv (rho n)) u)
    (pointConvolution (rho n) u) (pointConvolution (deriv (rho n)) u)
    (orbitMean_ae_pointConvolution (rho n) (rho_continuous n) (rho_hasCompactSupport n) u)
    (orbitMean_ae_pointConvolution (deriv (rho n)) (rho_deriv_continuous n)
      (rho_deriv_hasCompactSupport n) u)
    (mollified_hasDerivAt u (rho n) (rho_contDiff n) (rho_hasCompactSupport n))
    (pointConvolution_continuous (deriv (rho n)) (rho_deriv_continuous n)
      (rho_deriv_hasCompactSupport n) u) φ hφ x

theorem translation_commuting_map_orbitMean (B : TimeL2 E →L[ℝ] TimeL2 E)
    (hB : ∀ a u, B (timeTranslate a u) = timeTranslate a (B u))
    (κ : ℝ → ℝ) (hκ : Continuous κ) (hc : HasCompactSupport κ) (u : TimeL2 E) :
    B (orbitMean κ u) = orbitMean κ (B u) := by
  change B (∫ a : ℝ, κ a • timeTranslate a u) = _
  rw [← B.integral_comp_comm (orbitMean_integrable κ hκ hc u)]
  apply integral_congr_ae
  exact Eventually.of_forall fun a => by
    change B (κ a • timeTranslate a u) = κ a • timeTranslate a (B u)
    rw [map_smul,hB]

theorem translation_commuting_map_weakTime (B : TimeL2 E →L[ℝ] TimeL2 E)
    (hB : ∀ a u, B (timeTranslate a u) = timeTranslate a (B u))
    (u v : TimeL2 E) (hu : Task0606GenericRegularity.WeakTimeDerivative E u v) :
    Task0606GenericRegularity.WeakTimeDerivative E (B u) (B v) := by
  have hc (n : ℕ) : Task0606GenericRegularity.WeakTimeDerivative E
      (orbitMean (rho n) (B u)) (orbitMean (rho n) (B v)) := by
    have he : orbitMean (deriv (rho n)) (B u) = orbitMean (rho n) (B v) := by
      rw [← translation_commuting_map_orbitMean E B hB _ (rho_deriv_continuous n)
        (rho_deriv_hasCompactSupport n),weak_orbit_derivative_eq E u v hu n,
        translation_commuting_map_orbitMean E B hB _ (rho_continuous n) (rho_hasCompactSupport n)]
    rw [← he]
    exact weakTime_orbitMean E (B u) n
  have hl (w : TimeL2 E) : Tendsto (fun n : ℕ => orbitMean (rho n) w) atTop (𝓝 w) :=
    orbitMean_tendsto rho (Eventually.of_forall rho_nonneg) (Eventually.of_forall rho_integral_one)
      rho_support_tendsto w
  apply (Task0606GenericRegularity.mem_weakTimeSubmodule_iff E (B u,B v)).mp
  apply (Task0606GenericRegularity.weakTimeSubmodule E).isClosed.mem_of_tendsto
    ((hl (B u)).prodMk_nhds (hl (B v)))
  exact Eventually.of_forall fun n =>
    (Task0606GenericRegularity.mem_weakTimeSubmodule_iff E _).mpr (hc n)

theorem weakTime_add_smul (u ut v vt : TimeL2 E) (b : ℝ)
    (hu : Task0606GenericRegularity.WeakTimeDerivative E u ut)
    (hv : Task0606GenericRegularity.WeakTimeDerivative E v vt) :
    Task0606GenericRegularity.WeakTimeDerivative E (u+b•v) (ut+b•vt) := by
  apply (Task0606GenericRegularity.mem_weakTimeSubmodule_iff E (u+b•v,ut+b•vt)).mp
  exact (Task0606GenericRegularity.weakTimeSubmodule E).add_mem
    ((Task0606GenericRegularity.mem_weakTimeSubmodule_iff E (u,ut)).mpr hu)
    ((Task0606GenericRegularity.weakTimeSubmodule E).smul_mem b
      ((Task0606GenericRegularity.mem_weakTimeSubmodule_iff E (v,vt)).mpr hv))

theorem resolvent_commuting_map_spatialGraph (T : E →ₗ.[ℝ] E) (Q : E →L[ℝ] E) (b : ℝ)
    (hQ : ∀ f : E, (Q f, f - b • Q f) ∈ T.graph)
    (hleft : ∀ u v : E, (u,v) ∈ T.graph → Q (v+b•u) = u)
    (B : TimeL2 E →L[ℝ] TimeL2 E)
    (hB : ∀ f, B ((Q.compLpL 2 (volume : Measure ℝ)) f) =
      (Q.compLpL 2 (volume : Measure ℝ)) (B f))
    (u v : TimeL2 E) (hg : ∀ᵐ r : ℝ ∂(volume : Measure ℝ), (u r,v r) ∈ T.graph) :
    ∀ᵐ r : ℝ ∂(volume : Measure ℝ), (B u r,B v r) ∈ T.graph := by
  have hm := (mem_spatialL2Graph_iff E T Q b hQ hleft (u,v)).mpr hg
  have he : u = (Q.compLpL 2 (volume : Measure ℝ)) (v+b•u) :=
    sub_eq_zero.mp hm
  apply (mem_spatialL2Graph_iff E T Q b hQ hleft (B u,B v)).mp
  change B u - (Q.compLpL 2 (volume : Measure ℝ)) (B v+b•B u) = 0
  apply sub_eq_zero.mpr
  calc
    B u = B ((Q.compLpL 2 (volume : Measure ℝ)) (v+b•u)) := congrArg B he
    _ = (Q.compLpL 2 (volume : Measure ℝ)) (B (v+b•u)) := hB _
    _ = _ := by rw [map_add,map_smul]

theorem spatialGraph_weakTime_derivative (T : E →ₗ.[ℝ] E) (Q : E →L[ℝ] E) (b : ℝ)
    (hQ : ∀ f : E, (Q f, f - b • Q f) ∈ T.graph)
    (hleft : ∀ u v : E, (u,v) ∈ T.graph → Q (v+b•u) = u)
    (u ut v vt : TimeL2 E)
    (hu : Task0606GenericRegularity.WeakTimeDerivative E u ut)
    (hv : Task0606GenericRegularity.WeakTimeDerivative E v vt)
    (hg : ∀ᵐ r : ℝ ∂(volume : Measure ℝ), (u r,v r) ∈ T.graph) :
    ∀ᵐ r : ℝ ∂(volume : Measure ℝ), (ut r,vt r) ∈ T.graph := by
  have hm := (mem_spatialL2Graph_iff E T Q b hQ hleft (u,v)).mpr hg
  have he : u = (Q.compLpL 2 (volume : Measure ℝ)) (v+b•u) := sub_eq_zero.mp hm
  have hw := weakTime_map E Q (v+b•u) (vt+b•ut) (weakTime_add_smul E v vt u ut b hv hu)
  rw [← he] at hw
  have hder := Task0606GenericRegularity.weakTime_unique E hu hw
  apply (mem_spatialL2Graph_iff E T Q b hQ hleft (ut,vt)).mp
  exact sub_eq_zero.mpr hder

structure RegularInverse (T : E →ₗ.[ℝ] E) (σ shift : ℝ) where
  value : TimeL2 E →L[ℝ] TimeL2 E
  time : TimeL2 E →L[ℝ] TimeL2 E
  space : TimeL2 E →L[ℝ] TimeL2 E
  equation : ∀ f, ConstantEndEquation E T σ shift (value f) (time f) (space f) f
  unique : ∀ u ut uw f, ConstantEndEquation E T σ shift u ut uw f → value f = u
  mapTime : ∀ B ∈ ({value,time,space} : Set (TimeL2 E →L[ℝ] TimeL2 E)),
    ∀ u v, Task0606GenericRegularity.WeakTimeDerivative E u v →
      Task0606GenericRegularity.WeakTimeDerivative E (B u) (B v)
  mapSpace : ∀ B ∈ ({value,time,space} : Set (TimeL2 E →L[ℝ] TimeL2 E)),
    ∀ u v, (∀ᵐ r : ℝ ∂(volume : Measure ℝ), (u r,v r) ∈ T.graph) →
      ∀ᵐ r : ℝ ∂(volume : Measure ℝ), (B u r,B v r) ∈ T.graph
  mixed : ∀ u ut v vt,
    Task0606GenericRegularity.WeakTimeDerivative E u ut →
    Task0606GenericRegularity.WeakTimeDerivative E v vt →
    (∀ᵐ r : ℝ ∂(volume : Measure ℝ), (u r,v r) ∈ T.graph) →
    ∀ᵐ r : ℝ ∂(volume : Measure ℝ), (ut r,vt r) ∈ T.graph

theorem regularInverse_of_actual_inverse (T : E →ₗ.[ℝ] E) (Q : E →L[ℝ] E) (b σ shift gap : ℝ)
    (hQ : ∀ f : E, (Q f, f - b • Q f) ∈ T.graph)
    (hleft : ∀ u v : E, (u,v) ∈ T.graph → Q (v+b•u) = u)
    (hinv : ConstantEndInverse E T σ shift gap) : Nonempty (RegularInverse E T σ shift) := by
  classical
  obtain ⟨R,hR,hu⟩ := hinv
  let L := TimeL2 E
  let V := L × L × L
  let B : L →L[ℝ] L := (ContinuousLinearMap.fst ℝ L (L×L)).comp R
  let D : L →L[ℝ] L := ((ContinuousLinearMap.fst ℝ L L).comp
    (ContinuousLinearMap.snd ℝ L (L×L))).comp R
  let C : L →L[ℝ] L := ((ContinuousLinearMap.snd ℝ L L).comp
    (ContinuousLinearMap.snd ℝ L (L×L))).comp R
  have hcomp (F : V →L[ℝ] L)
      (hF : ∀ a w, F (timeTranslate a w.1,timeTranslate a w.2.1,timeTranslate a w.2.2) =
        timeTranslate a (F w))
      (hQF : ∀ w : V, F ((Q.compLpL 2 volume) w.1,(Q.compLpL 2 volume) w.2.1,
        (Q.compLpL 2 volume) w.2.2) = (Q.compLpL 2 volume) (F w)) :
      (∀ u v, Task0606GenericRegularity.WeakTimeDerivative E u v →
        Task0606GenericRegularity.WeakTimeDerivative E ((F.comp R) u) ((F.comp R) v)) ∧
      (∀ u v, (∀ᵐ r : ℝ ∂(volume : Measure ℝ), (u r,v r) ∈ T.graph) →
        ∀ᵐ r : ℝ ∂(volume : Measure ℝ), ((F.comp R) u r,(F.comp R) v r) ∈ T.graph) := by
    constructor
    · apply translation_commuting_map_weakTime E (F.comp R)
      intro a f
      change F (R (timeTranslate a f)) = _
      rw [inverse_commutes_translation E T σ shift R (fun f => (hR f).1) hu]
      exact hF a (R f)
    · apply resolvent_commuting_map_spatialGraph E T Q b hQ hleft (F.comp R)
      intro f
      change F (R ((Q.compLpL 2 volume) f)) = _
      rw [inverse_commutes_resolvent E T Q b σ shift hQ hleft R (fun f => (hR f).1) hu]
      exact hQF (R f)
  have hB := hcomp (ContinuousLinearMap.fst ℝ L (L×L)) (fun _ _ => rfl) (fun _ => rfl)
  have hD := hcomp ((ContinuousLinearMap.fst ℝ L L).comp
    (ContinuousLinearMap.snd ℝ L (L×L))) (fun _ _ => rfl) (fun _ => rfl)
  have hC := hcomp ((ContinuousLinearMap.snd ℝ L L).comp
    (ContinuousLinearMap.snd ℝ L (L×L))) (fun _ _ => rfl) (fun _ => rfl)
  refine ⟨⟨B,D,C,(fun f => (hR f).1),?_,?_,?_,?_⟩⟩
  · intro u ut uw f hf
    exact congrArg Prod.fst (hu u ut uw f hf)
  · intro F hF
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl | rfl
    · exact hB.1
    · exact hD.1
    · exact hC.1
  · intro F hF
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl | rfl
    · exact hB.2
    · exact hD.2
    · exact hC.2
  · exact spatialGraph_weakTime_derivative E T Q b hQ hleft

theorem jetWord_bound (k : ℕ) (x : JetWords k) : x.1.val + x.2.val ≤ k := by
  have hi := x.1.isLt
  have hj := x.2.isLt
  change x.2.val < k+1-x.1.val at hj
  omega

def liftedCoord (B D C : TimeL2 E →L[ℝ] TimeL2 E) (k : ℕ) :
    (i j : ℕ) → i+j ≤ k+1 → (JetArray E k →L[ℝ] TimeL2 E)
  | i,j+1,h => C.comp (jetEval E k i j (by omega))
  | 0,0,_ => B.comp (jetEval E k 0 0 (by omega))
  | i+1,0,h => D.comp (jetEval E k i 0 (by omega))

def liftJetRaw (B D C : TimeL2 E →L[ℝ] TimeL2 E) (k : ℕ) :
    JetArray E k →L[ℝ] JetArray E (k+1) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : JetWords (k+1) => TimeL2 E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun x : JetWords (k+1) =>
      liftedCoord E B D C k x.1.val x.2.val (jetWord_bound (k+1) x)))

theorem liftJetRaw_eval (B D C : TimeL2 E →L[ℝ] TimeL2 E) (k : ℕ)
    (f : JetArray E k) (i j : ℕ) (h : i+j ≤ k+1) :
    (liftJetRaw E B D C k f) (jetIdx (k+1) i j h) = liftedCoord E B D C k i j h f := rfl

theorem liftJetRaw_isJet (T : E →ₗ.[ℝ] E) (σ shift : ℝ)
    (r : RegularInverse E T σ shift) (k : ℕ) (f : JetArray E k) (hf : IsJet E T k f) :
    IsJet E T (k+1) (liftJetRaw E r.value r.time r.space k f) := by
  have htimeD := r.mapTime r.time (by simp)
  have htimeC := r.mapTime r.space (by simp)
  have hspaceC := r.mapSpace r.space (by simp)
  constructor
  · intro i j h
    simp only [liftJetRaw_eval]
    cases j with
    | zero =>
      cases i with
      | zero => exact (r.equation (f (jetIdx k 0 0 (by omega)))).1
      | succ i =>
        exact htimeD _ _ (hf.1 i 0 (by omega))
    | succ j =>
      exact htimeC _ _ (hf.1 i j (by omega))
  · intro i j h
    simp only [liftJetRaw_eval]
    cases j with
    | zero =>
      cases i with
      | zero => exact (r.equation (f (jetIdx k 0 0 (by omega)))).2.1
      | succ i =>
        exact r.mixed _ _ _ _
          (r.equation (f (jetIdx k i 0 (by omega)))).1
          (htimeC _ _ (hf.1 i 0 (by omega)))
          (r.equation (f (jetIdx k i 0 (by omega)))).2.1
    | succ j => exact hspaceC _ _ (hf.2 i j (by omega))

theorem spatialGraph_output_unique (T : E →ₗ.[ℝ] E) (u v w : TimeL2 E)
    (hv : ∀ᵐ r : ℝ ∂(volume : Measure ℝ), (u r,v r) ∈ T.graph)
    (hw : ∀ᵐ r : ℝ ∂(volume : Measure ℝ), (u r,w r) ∈ T.graph) : v = w := by
  apply Lp.ext
  filter_upwards [hv,hw] with r hvr hwr
  obtain ⟨x,hx,hTx⟩ := T.mem_graph_iff.mp hvr
  obtain ⟨y,hy,hTy⟩ := T.mem_graph_iff.mp hwr
  have hxy : x = y := Subtype.ext (hx.trans hy.symm)
  rw [hxy] at hTx
  exact hTx.symm.trans hTy

theorem liftJetRaw_lower_values (T : E →ₗ.[ℝ] E) (σ shift : ℝ)
    (r : RegularInverse E T σ shift) (k : ℕ) (f : JetArray E k) (hf : IsJet E T k f)
    (i j : ℕ) (h : i+j ≤ k) :
    (liftJetRaw E r.value r.time r.space k f) (jetIdx (k+1) i j (by omega)) =
      r.value (f (jetIdx k i j h)) := by
  rw [liftJetRaw_eval]
  cases j with
  | zero =>
    cases i with
    | zero => rfl
    | succ i =>
      exact Task0606GenericRegularity.weakTime_unique E
        (r.equation (f (jetIdx k i 0 (by omega)))).1
        (r.mapTime r.value (by simp) _ _ (hf.1 i 0 (by omega)))
  | succ j =>
    exact spatialGraph_output_unique E T _ _ _
      (r.equation (f (jetIdx k i j (by omega)))).2.1
      (r.mapSpace r.value (by simp) _ _ (hf.2 i j (by omega)))

theorem liftJetRaw_derivative_values (T : E →ₗ.[ℝ] E) (σ shift : ℝ)
    (r : RegularInverse E T σ shift) (k : ℕ) (f : JetArray E k) (hf : IsJet E T k f)
    (i j : ℕ) (h : i+j ≤ k) :
    (liftJetRaw E r.value r.time r.space k f) (jetIdx (k+1) (i+1) j (by omega)) =
      r.time (f (jetIdx k i j h)) ∧
    (liftJetRaw E r.value r.time r.space k f) (jetIdx (k+1) i (j+1) (by omega)) =
      r.space (f (jetIdx k i j h)) := by
  have hh := liftJetRaw_isJet E T σ shift r k f hf
  have ht := hh.1 i j (by omega)
  have hs := hh.2 i j (by omega)
  rw [liftJetRaw_lower_values E T σ shift r k f hf i j h] at ht hs
  exact ⟨Task0606GenericRegularity.weakTime_unique E ht (r.equation _).1,
    spatialGraph_output_unique E T _ _ _ hs (r.equation _).2.1⟩

run_cmd mark "LIFT_JET_BUILT"

def pullJetRaw (k di dj : ℕ) (h : di+dj ≤ 1) :
    JetArray E (k+1) →L[ℝ] JetArray E k :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : JetWords k => TimeL2 E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun x : JetWords k =>
      jetEval E (k+1) (x.1.val+di) (x.2.val+dj) (by
        have hx := jetWord_bound k x
        omega)))

theorem pullJetRaw_eval (k di dj : ℕ) (hd : di+dj ≤ 1)
    (u : JetArray E (k+1)) (i j : ℕ) (h : i+j ≤ k) :
    pullJetRaw E k di dj hd u (jetIdx k i j h) =
      u (jetIdx (k+1) (i+di) (j+dj) (by omega)) := rfl

theorem pullJetRaw_isJet (T : E →ₗ.[ℝ] E) (k di dj : ℕ) (hd : di+dj ≤ 1)
    (u : JetArray E (k+1)) (hu : IsJet E T (k+1) u) :
    IsJet E T k (pullJetRaw E k di dj hd u) := by
  constructor
  · intro i j h
    simp only [pullJetRaw_eval]
    have he : i+1+di = i+di+1 := by omega
    simpa only [he] using hu.1 (i+di) (j+dj) (by omega)
  · intro i j h
    simp only [pullJetRaw_eval]
    have he : j+1+dj = j+dj+1 := by omega
    simpa only [he] using hu.2 (i+di) (j+dj) (by omega)

def cylinderJetOperatorRaw (σ shift : ℝ) (k : ℕ) : JetArray E (k+1) →L[ℝ] JetArray E k :=
  σ • pullJetRaw E k 1 0 (by omega) + pullJetRaw E k 0 1 (by omega) +
    shift • pullJetRaw E k 0 0 (by omega)

theorem cylinderJetOperatorRaw_eval (σ shift : ℝ) (k : ℕ) (u : JetArray E (k+1))
    (i j : ℕ) (h : i+j ≤ k) :
    cylinderJetOperatorRaw E σ shift k u (jetIdx k i j h) =
      σ • u (jetIdx (k+1) (i+1) j (by omega)) +
      u (jetIdx (k+1) i (j+1) (by omega)) +
      shift • u (jetIdx (k+1) i j (by omega)) := by
  rfl

theorem cylinderJetOperatorRaw_mem (T : E →ₗ.[ℝ] E) (σ shift : ℝ)
    (G : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E))
    (hG : ∀ p : TimeL2 E × TimeL2 E, p ∈ G ↔
      ∀ᵐ r : ℝ ∂(volume : Measure ℝ), (p.1 r,p.2 r) ∈ T.graph)
    (k : ℕ) (u : jetSpace E G (k+1)) :
    cylinderJetOperatorRaw E σ shift k u.val ∈ jetSpace E G k := by
  have hu := (mem_jetSpace_iff E T G hG (k+1) u.val).mp u.property
  have hm (di dj : ℕ) (h : di+dj ≤ 1) : pullJetRaw E k di dj h u.val ∈ jetSpace E G k :=
    (mem_jetSpace_iff E T G hG k _).mpr (pullJetRaw_isJet E T k di dj h u.val hu)
  exact (jetSpace E G k).add_mem
    ((jetSpace E G k).add_mem ((jetSpace E G k).smul_mem σ (hm 1 0 (by omega)))
      (hm 0 1 (by omega))) ((jetSpace E G k).smul_mem shift (hm 0 0 (by omega)))

def cylinderJetOperator (T : E →ₗ.[ℝ] E) (σ shift : ℝ)
    (G : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E))
    (hG : ∀ p : TimeL2 E × TimeL2 E, p ∈ G ↔
      ∀ᵐ r : ℝ ∂(volume : Measure ℝ), (p.1 r,p.2 r) ∈ T.graph)
    (k : ℕ) : jetSpace E G (k+1) →L[ℝ] jetSpace E G k :=
  ((cylinderJetOperatorRaw E σ shift k).comp (jetSpace E G (k+1)).toSubmodule.subtypeL).codRestrict
    (jetSpace E G k).toSubmodule (cylinderJetOperatorRaw_mem E T σ shift G hG k)

def cylinderJetInverse (T : E →ₗ.[ℝ] E) (σ shift : ℝ)
    (G : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E))
    (hG : ∀ p : TimeL2 E × TimeL2 E, p ∈ G ↔
      ∀ᵐ r : ℝ ∂(volume : Measure ℝ), (p.1 r,p.2 r) ∈ T.graph)
    (r : RegularInverse E T σ shift) (k : ℕ) : jetSpace E G k →L[ℝ] jetSpace E G (k+1) :=
  ((liftJetRaw E r.value r.time r.space k).comp (jetSpace E G k).toSubmodule.subtypeL).codRestrict
    (jetSpace E G (k+1)).toSubmodule (fun f =>
      (mem_jetSpace_iff E T G hG (k+1) _).mpr (liftJetRaw_isJet E T σ shift r k f.val
        ((mem_jetSpace_iff E T G hG k f.val).mp f.property)))

theorem cylinderJet_right_inverse (T : E →ₗ.[ℝ] E) (σ shift : ℝ)
    (G : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E))
    (hG : ∀ p : TimeL2 E × TimeL2 E, p ∈ G ↔
      ∀ᵐ r : ℝ ∂(volume : Measure ℝ), (p.1 r,p.2 r) ∈ T.graph)
    (r : RegularInverse E T σ shift) (k : ℕ) :
    (cylinderJetOperator E T σ shift G hG k).comp (cylinderJetInverse E T σ shift G hG r k) =
      ContinuousLinearMap.id ℝ (jetSpace E G k) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply PiLp.ext
  intro x
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := x
  change j < k+1-i at hj
  have h : i+j ≤ k := by omega
  have hf := (mem_jetSpace_iff E T G hG k f.val).mp f.property
  change cylinderJetOperatorRaw E σ shift k (liftJetRaw E r.value r.time r.space k f.val)
    (jetIdx k i j h) = f.val (jetIdx k i j h)
  rw [cylinderJetOperatorRaw_eval,
    (liftJetRaw_derivative_values E T σ shift r k f.val hf i j h).1,
    (liftJetRaw_derivative_values E T σ shift r k f.val hf i j h).2,
    liftJetRaw_lower_values E T σ shift r k f.val hf i j h]
  exact (r.equation _).2.2.symm

theorem inverse_value_of_operator (T : E →ₗ.[ℝ] E) (σ shift : ℝ)
    (G : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E))
    (hG : ∀ p : TimeL2 E × TimeL2 E, p ∈ G ↔
      ∀ᵐ r : ℝ ∂(volume : Measure ℝ), (p.1 r,p.2 r) ∈ T.graph)
    (r : RegularInverse E T σ shift) (k : ℕ) (u : jetSpace E G (k+1)) :
    r.value (jetValue E G k (cylinderJetOperator E T σ shift G hG k u)) =
      jetValue E G (k+1) u := by
  have hu := (mem_jetSpace_iff E T G hG (k+1) u.val).mp u.property
  apply r.unique (u.val (jetIdx (k+1) 0 0 (by omega)))
    (u.val (jetIdx (k+1) 1 0 (by omega))) (u.val (jetIdx (k+1) 0 1 (by omega)))
  exact ⟨hu.1 0 0 (by omega),hu.2 0 0 (by omega),rfl⟩

theorem cylinderJetOperator_injective (T : E →ₗ.[ℝ] E) (σ shift : ℝ)
    (G : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E))
    (hG : ∀ p : TimeL2 E × TimeL2 E, p ∈ G ↔
      ∀ᵐ r : ℝ ∂(volume : Measure ℝ), (p.1 r,p.2 r) ∈ T.graph)
    (r : RegularInverse E T σ shift) (k : ℕ) :
    Function.Injective (cylinderJetOperator E T σ shift G hG k) := by
  intro u v huv
  apply jetValue_injective E T G hG (k+1)
  rw [← inverse_value_of_operator E T σ shift G hG r k u,
      ← inverse_value_of_operator E T σ shift G hG r k v,huv]

theorem cylinderJet_left_inverse (T : E →ₗ.[ℝ] E) (σ shift : ℝ)
    (G : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E))
    (hG : ∀ p : TimeL2 E × TimeL2 E, p ∈ G ↔
      ∀ᵐ r : ℝ ∂(volume : Measure ℝ), (p.1 r,p.2 r) ∈ T.graph)
    (r : RegularInverse E T σ shift) (k : ℕ) :
    (cylinderJetInverse E T σ shift G hG r k).comp (cylinderJetOperator E T σ shift G hG k) =
      ContinuousLinearMap.id ℝ (jetSpace E G (k+1)) := by
  apply ContinuousLinearMap.ext
  intro u
  apply cylinderJetOperator_injective E T σ shift G hG r k
  exact congrArg (fun F : jetSpace E G k →L[ℝ] jetSpace E G k =>
    F (cylinderJetOperator E T σ shift G hG k u))
      (cylinderJet_right_inverse E T σ shift G hG r k)

def AllFiniteGraphInverse (T : E →ₗ.[ℝ] E) (σ shift : ℝ) : Prop :=
  ∃ S : ∀ k : ℕ, ClosedSubmodule ℝ (JetArray E k),
    (∀ k w, w ∈ (S k).toSubmodule ↔ IsJet E T k w) ∧
    ∃ (J : ∀ k : ℕ, S k →L[ℝ] TimeL2 E)
      (P : ∀ k : ℕ, S (k+1) →L[ℝ] S k) (R : ∀ k : ℕ, S k →L[ℝ] S (k+1)),
      (∀ k, Function.Injective (J k)) ∧
      (∀ k u, J k u = (u : JetArray E k) (jetIdx k 0 0 (by omega))) ∧
      (∀ k (u : S (k+1)) i j (h : i+j ≤ k),
        (P k u : JetArray E k) (jetIdx k i j h) =
          σ • (u : JetArray E (k+1)) (jetIdx (k+1) (i+1) j (by omega)) +
          (u : JetArray E (k+1)) (jetIdx (k+1) i (j+1) (by omega)) +
          shift • (u : JetArray E (k+1)) (jetIdx (k+1) i j (by omega))) ∧
      (∀ k, (R k).comp (P k) = ContinuousLinearMap.id ℝ (S (k+1)) ∧
        (P k).comp (R k) = ContinuousLinearMap.id ℝ (S k)) ∧
      (∀ k, ∃ C > (0 : ℝ), ∀ f : S k, ‖R k f‖ ≤ C * ‖f‖) ∧
      (∀ k (u : S 1) (f : S k), J 0 (P 0 u) = J k f →
        ∃ v : S (k+1), J (k+1) v = J 1 u)

theorem allFiniteGraphInverse_of_constantInverse (T : E →ₗ.[ℝ] E)
    (Q : E →L[ℝ] E) (σ shift gap : ℝ)
    (hQ : ∀ f : E, (Q f,f-shift•Q f) ∈ T.graph)
    (hleft : ∀ u v : E, (u,v) ∈ T.graph → Q (v+shift•u) = u)
    (hinv : ConstantEndInverse E T σ shift gap) : AllFiniteGraphInverse E T σ shift := by
  classical
  obtain ⟨r⟩ := regularInverse_of_actual_inverse E T Q shift σ shift gap hQ hleft hinv
  let G := spatialL2Graph E Q shift
  have hG := mem_spatialL2Graph_iff E T Q shift hQ hleft
  let S := jetSpace E G
  let J := jetValue E G
  let P := cylinderJetOperator E T σ shift G hG
  let R := cylinderJetInverse E T σ shift G hG r
  refine ⟨S,mem_jetSpace_iff E T G hG,J,P,R,?_,?_,?_,?_,?_,?_⟩
  · exact jetValue_injective E T G hG
  · intro k u; rfl
  · intro k u i j h
    exact cylinderJetOperatorRaw_eval E σ shift k u.val i j h
  · intro k
    exact ⟨cylinderJet_left_inverse E T σ shift G hG r k,
      cylinderJet_right_inverse E T σ shift G hG r k⟩
  · intro k
    refine ⟨‖R k‖+1,by positivity,?_⟩
    intro f
    have hh := (R k).le_opNorm f
    nlinarith only [hh,norm_nonneg f]
  · intro k u f he
    refine ⟨R k f,?_⟩
    change (liftJetRaw E r.value r.time r.space k f.val) (jetIdx (k+1) 0 0 (by omega)) = _
    rw [liftJetRaw_lower_values E T σ shift r k f.val
      ((mem_jetSpace_iff E T G hG k f.val).mp f.property) 0 0 (by omega)]
    change r.value (J k f) = J 1 u
    rw [← he]
    exact inverse_value_of_operator E T σ shift G hG r 0 u

theorem allFiniteGraphInverse_of_shifted_bounds (T : E →ₗ.[ℝ] E)
    (hAdj : T.adjoint = T) (σ shift gap : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hb : EndSlotBounds E T shift gap) (a : ℝ) (ha : |a| < gap) :
    AllFiniteGraphInverse E T σ (shift-a) := by
  obtain ⟨Q,hQnorm,hQ,hleft⟩ := hb.2.2 a ha
  have hQ' (f : E) : (Q f,f-(shift-a)•Q f) ∈ T.graph := by
    convert hQ f using 1
    congr 1
    rw [sub_smul,sub_smul]
    abel
  exact allFiniteGraphInverse_of_constantInverse E T Q σ (shift-a) (gap-|a|) hQ' hleft
    (constant_inverse_extra_shift E T hAdj σ shift gap hσ hb a ha)

run_cmd mark "JET_FOUNDATION_END"

end Jets

run_cmd mark "FIRST_ORIGINAL_CONTRACT_BEGIN"

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 300000 in
theorem actual_allFiniteData :
∀ (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hnu : 0 < (n : ℝ))
  (_hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
    (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
  (z₀ : Circle) (lambda : birthTargetResidueInterval m),
  birthTargetLowerResidue m < lambda.val →
  let K := SourceMarkedFamilyAlignment.sourceRepresentative m
  let E := H K (n : ℝ)
  let A := fun s : Bool => if s then
    SourceOriginalCollarGaugeNormalization.residueB m hm lambda
    else SourceOriginalCollarGaugeNormalization.referenceB m hm lambda.val
  let T := fun s : Bool =>
    minimalHessian K hnu z₀ (A s).form (A s).mem_su2 (A s).smooth
  let L := TimeL2 E
  ∃ eta : ℝ, 0 < eta ∧
  ∀ (δ : ℝ), 0 < δ → δ < eta / 2 →
  ∀ (s : Bool) (σ : ℝ), (σ = 1 ∨ σ = -1) →
  let shift := if s then (0 : ℝ) else -δ
  let gap := if s then eta else δ
  ∀ a : ℝ, |a| < gap →
  AllFiniteGraphInverse E (T s) σ (shift - a) := by
  intro m hm n hnu hlarge z₀ lambda hlo
  dsimp only
  run_tac (liftM (mark "FIRST_INPUTS_ENTERED") : Lean.Elab.Tactic.TacticM Unit)
  let K : Representative := sourceRepresentative m
  let E : Type := H K (n : ℝ)
  run_tac (liftM (mark "FIRST_HILBERT_FIXED") : Lean.Elab.Tactic.TacticM Unit)
  let T : Bool → (E →ₗ.[ℝ] E) := fun s : Bool => minimalHessian K hnu z₀ (endConnection m hm lambda s).form
    (endConnection m hm lambda s).mem_su2 (endConnection m hm lambda s).smooth
  run_tac (liftM (mark "FIRST_HESSIAN_FIXED") : Lean.Elab.Tactic.TacticM Unit)
  have hdata := actual_shifted_lower_bounds m hm n hnu hlarge z₀ lambda hlo
  let eta : ℝ := Classical.choose hdata
  have heta : 0 < eta := (Classical.choose_spec hdata).1
  have hb := (Classical.choose_spec hdata).2
  run_tac (liftM (mark "FIRST_SHIFT_BOUNDS_SUPPLIED") : Lean.Elab.Tactic.TacticM Unit)
  refine ⟨eta,heta,?_⟩
  intro δ hδ hsmall s σ hσ
  intro a ha
  run_tac (liftM (mark "FIRST_EXTRA_SHIFT_ENTERED") : Lean.Elab.Tactic.TacticM Unit)
  change AllFiniteGraphInverse E (T s) σ ((if s then 0 else -δ)-a)
  run_tac (liftM (mark "FIRST_WHOLE_TARGET_IDENTIFIED") : Lean.Elab.Tactic.TacticM Unit)
  exact allFiniteGraphInverse_of_shifted_bounds E (T s)
    (end_adjoint_and_compact m hm n hnu hlarge z₀ lambda s).1
    σ (if s then 0 else -δ) (if s then eta else δ) hσ (hb δ hδ hsmall s) a ha


set_option maxHeartbeats 500000 in
theorem original_rc_shifted_cylinder_has_all_finite_graph_inverses :
    original_rc_shifted_cylinder_has_all_finite_graph_inversesExpected := by
  exact actual_allFiniteData

run_cmd mark "FIRST_ORIGINAL_CONTRACT_END"

/- Positive-half-line weak graphs and scalar multipliers, using the literal
restricted measure and interior tests in the original public contracts. -/
section HalfCylinder
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

abbrev HalfMeasure : Measure ℝ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
abbrev HalfL2 := Lp E 2 HalfMeasure

def HalfWeak (u v : HalfL2 E) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ Ioi (0 : ℝ) → ∀ b : E,
    (∫ r, deriv ψ r * inner ℝ b (u r) ∂HalfMeasure) =
      -(∫ r, ψ r * inner ℝ b (v r) ∂HalfMeasure)

theorem half_compact_pairing_integrable (u : HalfL2 E)
    (g : ℝ → ℝ) (hg : Continuous g) (hc : HasCompactSupport g) (x : E) :
    Integrable (fun r => g r * inner ℝ x (u r)) HalfMeasure := by
  have hi : Integrable (fun r => g r • u r) HalfMeasure :=
    ((Lp.memLp u).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable_smul_left_of_hasCompactSupport hg hc
  have hint := (innerSL ℝ x).integrable_comp hi
  change Integrable (fun r => inner ℝ x (g r • u r)) HalfMeasure at hint
  simpa only [real_inner_smul_right] using hint

theorem half_weak_product (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (u du v dv : HalfL2 E) (hu : HalfWeak E u du)
    (hv : (fun r => v r) =ᵐ[HalfMeasure] fun r => χ r • u r)
    (hdv : (fun r => dv r) =ᵐ[HalfMeasure] fun r => χ r • du r + deriv χ r • u r) :
    HalfWeak E v dv := by
  intro φ hφ hc hs x
  let g : ℝ → ℝ := fun r => χ r * φ r
  have hg : ContDiff ℝ ∞ g := hχ.mul hφ
  have hgc : HasCompactSupport g := hc.mul_left
  have hgs : tsupport g ⊆ Ioi (0 : ℝ) :=
    (tsupport_mul_subset_right (f := χ) (g := φ)).trans hs
  have hweak := hu g hg hgc hgs x
  have hd (r : ℝ) : deriv g r = deriv χ r * φ r + χ r * deriv φ r :=
    ((hχ.differentiable (by simp) r).hasDerivAt.mul
      (hφ.differentiable (by simp) r).hasDerivAt).deriv
  have hi1 : Integrable (fun r => (deriv χ r * φ r) * inner ℝ x (u r)) HalfMeasure :=
    half_compact_pairing_integrable E u _
      ((hχ.continuous_deriv (by simp)).mul hφ.continuous) hc.mul_left x
  have hi2 : Integrable (fun r => (χ r * deriv φ r) * inner ℝ x (u r)) HalfMeasure :=
    half_compact_pairing_integrable E u _
      (hχ.continuous.mul (hφ.continuous_deriv (by simp))) hc.deriv.mul_left x
  have heq : (fun r => deriv g r * inner ℝ x (u r)) =
      (fun r => (deriv χ r * φ r) * inner ℝ x (u r)) +
      (fun r => (χ r * deriv φ r) * inner ℝ x (u r)) := by
    funext r
    rw [hd,add_mul]
    rfl
  rw [heq] at hweak
  change (∫ r, (deriv χ r * φ r) * inner ℝ x (u r) +
    (χ r * deriv φ r) * inner ℝ x (u r) ∂HalfMeasure) = _ at hweak
  rw [integral_add hi1 hi2] at hweak
  have h1 : (∫ r, deriv φ r * inner ℝ x (v r) ∂HalfMeasure) =
      ∫ r, (χ r * deriv φ r) * inner ℝ x (u r) ∂HalfMeasure := by
    apply integral_congr_ae
    filter_upwards [hv] with r hr
    rw [hr,real_inner_smul_right]
    ring
  have h2 : (∫ r, φ r * inner ℝ x (dv r) ∂HalfMeasure) =
      (∫ r, g r * inner ℝ x (du r) ∂HalfMeasure) +
      ∫ r, (deriv χ r * φ r) * inner ℝ x (u r) ∂HalfMeasure := by
    have hicu := half_compact_pairing_integrable E du g hg.continuous hgc x
    rw [← integral_add hicu hi1]
    apply integral_congr_ae
    filter_upwards [hdv] with r hr
    rw [hr,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    dsimp only [g,Pi.add_apply]
    ring
  rw [h1,h2]
  linarith only [hweak]

theorem integral_zeroExtend_pairing (f : ℝ → E) (U : TimeL2 E)
    (hU : (fun r => U r) =ᵐ[volume] fun r => if 0 < r then f r else 0)
    (g : ℝ → ℝ) (x : E) :
    (∫ r, g r * inner ℝ x (U r)) = ∫ r, g r * inner ℝ x (f r) ∂HalfMeasure := by
  rw [show HalfMeasure = (volume : Measure ℝ).restrict (Ioi (0 : ℝ)) from rfl,
    ← integral_indicator isOpen_Ioi.measurableSet]
  apply integral_congr_ae
  filter_upwards [hU] with r hr
  rw [hr]
  by_cases hp : 0 < r
  · simp only [if_pos hp,Set.indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hp)]
  · simp only [if_neg hp,inner_zero_right,mul_zero,Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hp)]

theorem half_localized_to_whole (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ Ioi (0 : ℝ)) (u du : HalfL2 E) (hu : HalfWeak E u du)
    (U DU : TimeL2 E)
    (hU : (fun r => U r) =ᵐ[volume] fun r => if 0 < r then χ r • u r else 0)
    (hDU : (fun r => DU r) =ᵐ[volume] fun r =>
      if 0 < r then χ r • du r + deriv χ r • u r else 0) :
    Task0606GenericRegularity.WeakTimeDerivative E U DU := by
  intro φ hc x
  let g : ℝ → ℝ := fun r => χ r * φ r
  have hg : ContDiff ℝ ∞ g := hχ.mul (φ.smooth ⊤)
  have hgc : HasCompactSupport g := hc.mul_left
  have hgs : tsupport g ⊆ Ioi (0 : ℝ) :=
    (tsupport_mul_subset_left (f := χ) (g := (φ : ℝ → ℝ))).trans hs
  have hw := hu g hg hgc hgs x
  have hd (r : ℝ) : deriv g r = deriv χ r * φ r + χ r * deriv (φ : ℝ → ℝ) r :=
    ((hχ.differentiable (by simp) r).hasDerivAt.mul (φ.hasDerivAt r)).deriv
  have hi1 : Integrable (fun r => (deriv χ r * φ r) * inner ℝ x (u r)) HalfMeasure :=
    half_compact_pairing_integrable E u _
      ((hχ.continuous_deriv (by simp)).mul φ.continuous) hc.mul_left x
  have hi2 : Integrable (fun r => (χ r * deriv (φ : ℝ → ℝ) r) * inner ℝ x (u r)) HalfMeasure :=
    half_compact_pairing_integrable E u _
      (hχ.continuous.mul (SchwartzMap.derivCLM ℝ ℝ φ).continuous) hc.deriv.mul_left x
  have hic : Integrable (fun r => g r * inner ℝ x (du r)) HalfMeasure :=
    half_compact_pairing_integrable E du g hg.continuous hgc x
  have heq : (fun r => deriv g r * inner ℝ x (u r)) =
      (fun r => (deriv χ r * φ r) * inner ℝ x (u r)) +
      (fun r => (χ r * deriv (φ : ℝ → ℝ) r) * inner ℝ x (u r)) := by
    funext r
    rw [hd,add_mul]
    rfl
  rw [heq] at hw
  change (∫ r, (deriv χ r * φ r) * inner ℝ x (u r) +
    (χ r * deriv (φ : ℝ → ℝ) r) * inner ℝ x (u r) ∂HalfMeasure) = _ at hw
  rw [integral_add hi1 hi2] at hw
  have h1 : (∫ r, deriv (φ : ℝ → ℝ) r * inner ℝ x (U r)) =
      ∫ r, (χ r * deriv (φ : ℝ → ℝ) r) * inner ℝ x (u r) ∂HalfMeasure := by
    rw [integral_zeroExtend_pairing E _ U hU]
    apply integral_congr_ae
    exact Eventually.of_forall fun r => by
      dsimp only
      rw [real_inner_smul_right]
      ring
  have h2 : (∫ r, φ r * inner ℝ x (DU r)) =
      (∫ r, g r * inner ℝ x (du r) ∂HalfMeasure) +
      ∫ r, (deriv χ r * φ r) * inner ℝ x (u r) ∂HalfMeasure := by
    rw [integral_zeroExtend_pairing E _ DU hDU,← integral_add hic hi1]
    apply integral_congr_ae
    exact Eventually.of_forall fun r => by
      dsimp only
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
      dsimp only [g,Pi.add_apply]
      ring
  have h : (∫ r, deriv (φ : ℝ → ℝ) r * inner ℝ x (U r)) =
      -(∫ r, φ r * inner ℝ x (DU r)) := by rw [h1,h2]; linarith only [hw]
  simpa only [real_inner_comm] using h

end HalfCylinder

/- Smooth bounded approximations to the exact exponential weight. Their
logarithmic derivatives are bounded by c uniformly in the truncation level. -/
def truncatedExp (c N r : ℝ) : ℝ := Real.exp (c*r) / (1+Real.exp (c*r-N))
def truncatedExpDerivative (c N r : ℝ) : ℝ :=
  c * Real.exp (c*r) / (1+Real.exp (c*r-N))^2

theorem truncatedExp_contDiff (c N : ℝ) : ContDiff ℝ ∞ (truncatedExp c N) := by
  unfold truncatedExp
  fun_prop (disch := intro r; positivity)

theorem truncatedExp_hasDerivAt (c N r : ℝ) :
    HasDerivAt (truncatedExp c N) (truncatedExpDerivative c N r) r := by
  have h1 := ((hasDerivAt_id r).const_mul c).exp
  have h2 := (((hasDerivAt_id r).const_mul c).sub_const N).exp.const_add 1
  have h := h1.div h2 (by positivity : 1+Real.exp (c*r-N) ≠ 0)
  simp only [id_eq,mul_one] at h
  convert h using 1
  · rfl
  · unfold truncatedExpDerivative
    field_simp
    <;> ring

theorem truncatedExp_pos (c N r : ℝ) : 0 < truncatedExp c N r := by
  unfold truncatedExp
  positivity

theorem truncatedExp_le_exp (c N r : ℝ) : truncatedExp c N r ≤ Real.exp (c*r) := by
  apply (div_le_iff₀ (by positivity : 0 < 1+Real.exp (c*r-N))).mpr
  nlinarith only [Real.exp_pos (c*r),Real.exp_pos (c*r-N)]

theorem truncatedExp_le_level (c N r : ℝ) : truncatedExp c N r ≤ Real.exp N := by
  unfold truncatedExp
  apply (div_le_iff₀ (by positivity : 0 < 1+Real.exp (c*r-N))).mpr
  have he : Real.exp (c*r) = Real.exp N * Real.exp (c*r-N) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  nlinarith only [Real.exp_pos N]

theorem truncatedExp_derivative_bounds (c N r : ℝ) (hc : 0 ≤ c) :
    0 ≤ truncatedExpDerivative c N r ∧
      truncatedExpDerivative c N r ≤ c * truncatedExp c N r := by
  unfold truncatedExpDerivative truncatedExp
  have he := Real.exp_pos (c*r-N)
  have hden : 0 < 1+Real.exp (c*r-N) := by positivity
  constructor
  · positivity
  · calc
      _ = (c * Real.exp (c*r) / (1+Real.exp (c*r-N))) / (1+Real.exp (c*r-N)) := by
        rw [div_div,pow_two]
      _ ≤ c * Real.exp (c*r) / (1+Real.exp (c*r-N)) :=
        div_le_self (by positivity) (by linarith)
      _ = _ := by ring

theorem truncatedExp_tendsto (c r : ℝ) :
    Tendsto (fun N : ℕ => truncatedExp c (N : ℝ) r) atTop (𝓝 (Real.exp (c*r))) := by
  have he : Tendsto (fun N : ℕ => Real.exp (c*r-(N : ℝ))) atTop (𝓝 (0 : ℝ)) :=
    Real.tendsto_exp_atBot.comp (by
      apply tendsto_atBot.mpr
      intro b
      have hN : ∀ᶠ N : ℕ in atTop, c*r-b ≤ (N : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
      filter_upwards [hN] with N hNr
      linarith only [hNr])
  have hn : Tendsto (fun _ : ℕ => Real.exp (c*r)) atTop (𝓝 (Real.exp (c*r))) := tendsto_const_nhds
  have hd := hn.div (tendsto_const_nhds.add he) (by norm_num : (1:ℝ)+0 ≠ 0)
  simp only [add_zero,div_one] at hd
  apply hd.congr'
  exact Eventually.of_forall fun N => rfl

section UniformLimit
variable {E : Type*} [NormedAddCommGroup E] (μ : Measure ℝ)

theorem memLp_limit_of_uniform_L2_bound
    (f : ℕ → ℝ → E) (g : ℝ → E) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : AEStronglyMeasurable g μ)
    (ht : ∀ᵐ r : ℝ ∂μ, Tendsto (fun n => f n r) atTop (𝓝 (g r)))
    (hb : ∀ n, ‖(hf n).toLp (f n)‖ ≤ C) :
    ∃ hm : MemLp g 2 μ, ‖hm.toLp g‖ ≤ C := by
  have he (n : ℕ) : eLpNorm (f n) 2 μ ≤ ENNReal.ofReal C := by
    apply (ENNReal.toReal_le_toReal (hf n).eLpNorm_ne_top (by simp)).mp
    have hn := hb n
    rw [Lp.norm_toLp] at hn
    simpa only [ENNReal.toReal_ofReal hC] using hn
  have hlim : eLpNorm g 2 μ ≤ ENNReal.ofReal C :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall he) (fun n => (hf n).aestronglyMeasurable) hg ht
  have hm : MemLp g 2 μ := hlim.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hm,?_⟩
  rw [Lp.norm_toLp]
  have hreal := ENNReal.toReal_mono (by simp : ENNReal.ofReal C ≠ (∞ : ℝ≥0∞)) hlim
  simpa only [ENNReal.toReal_ofReal hC] using hreal

end UniformLimit

theorem truncatedExpDerivative_tendsto (c r : ℝ) :
    Tendsto (fun N : ℕ => truncatedExpDerivative c (N : ℝ) r) atTop
      (𝓝 (c * Real.exp (c*r))) := by
  have he : Tendsto (fun N : ℕ => Real.exp (c*r-(N : ℝ))) atTop (𝓝 (0 : ℝ)) :=
    Real.tendsto_exp_atBot.comp (by
      apply tendsto_atBot.mpr
      intro b
      have hN : ∀ᶠ N : ℕ in atTop, c*r-b ≤ (N : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
      filter_upwards [hN] with N hNr
      linarith only [hNr])
  have hn : Tendsto (fun _ : ℕ => c * Real.exp (c*r)) atTop (𝓝 (c * Real.exp (c*r))) := tendsto_const_nhds
  have hd := hn.div ((tendsto_const_nhds.add he).pow 2) (by norm_num : ((1:ℝ)+0)^2 ≠ 0)
  simp only [add_zero,one_pow,div_one] at hd
  apply hd.congr'
  exact Eventually.of_forall fun N => rfl

section WeightAbsorption
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem constantEquation_norm_estimates (T : E →ₗ.[ℝ] E) (σ b gap : ℝ)
    (hinv : ConstantEndInverse E T σ b gap)
    (u ut uw f : TimeL2 E) (hu : ConstantEndEquation E T σ b u ut uw f) :
    ‖u‖ ≤ gap⁻¹ * ‖f‖ ∧ ‖ut‖ ≤ ‖f‖ ∧ ‖uw‖ ≤ ‖f‖ + |b| * ‖u‖ := by
  obtain ⟨R,hR,huniq⟩ := hinv
  have he := huniq u ut uw f hu
  have hh := (hR f).2
  rw [he] at hh
  refine ⟨hh.1,hh.2.1,?_⟩
  have htri := norm_sub_le (uw+b•u) (b•u)
  rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs] at htri
  exact htri.trans (add_le_add hh.2.2 (le_refl (|b| * ‖u‖)))

/-- The same inverse absorbs a uniformly bounded logarithmic derivative and
a sufficiently small actual same-time lower tail. -/
theorem weighted_tail_absorption (T : E →ₗ.[ℝ] E) (σ b gap c ε : ℝ)
    (hgap : 0 < gap) (hc : 0 ≤ c) (hε : 0 ≤ ε) (hsmall : c+ε < gap)
    (hinv : ConstantEndInverse E T σ b gap) :
    ∃ C > (0 : ℝ), ∀ u ut uw f g h v : TimeL2 E,
      ConstantEndEquation E T σ b u ut uw f →
      f = g+h+v → ‖h‖ ≤ c*‖u‖ → ‖v‖ ≤ ε*‖u‖ →
      ‖u‖+‖ut‖+‖uw‖ ≤ C*‖g‖ := by
  let L := (gap-c-ε)⁻¹
  have hpos : 0 < gap-c-ε := by linarith only [hsmall]
  have hL : 0 < L := inv_pos.mpr hpos
  let C := L+2*(1+(c+ε)*L)+|b| *L
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨C,hC,?_⟩
  intro u ut uw f g h v hsol hf hh hv
  have he := constantEquation_norm_estimates E T σ b gap hinv u ut uw f hsol
  have hfBound : ‖f‖ ≤ ‖g‖+(c+ε)*‖u‖ := by
    have h1 := norm_add_le (g+h) v
    have h2 := norm_add_le g h
    rw [← hf] at h1
    nlinarith only [h1,h2,hh,hv]
  have hcoercive : gap*‖u‖ ≤ ‖f‖ := by
    have hm := mul_le_mul_of_nonneg_left he.1 hgap.le
    simpa only [← mul_assoc,mul_inv_cancel₀ (ne_of_gt hgap),one_mul] using hm
  have hu : ‖u‖ ≤ L*‖g‖ := by
    have haux : (gap-c-ε)*‖u‖ ≤ ‖g‖ := by nlinarith only [hcoercive,hfBound]
    have hm := mul_le_mul_of_nonneg_left haux hL.le
    simpa only [← mul_assoc,inv_mul_cancel₀ (ne_of_gt hpos),one_mul,L] using hm
  have hff : ‖f‖ ≤ (1+(c+ε)*L)*‖g‖ := by
    have hm := mul_le_mul_of_nonneg_left hu (add_nonneg hc hε)
    nlinarith only [hfBound,hm]
  have hbU := mul_le_mul_of_nonneg_left hu (abs_nonneg b)
  dsimp only [C]
  nlinarith only [hu,he.2.1,he.2.2,hff,hbU]

end WeightAbsorption

def tailCutoff (R r : ℝ) : ℝ := Real.smoothTransition (r-R)

theorem tailCutoff_contDiff (R : ℝ) : ContDiff ℝ ∞ (tailCutoff R) := by
  exact Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem tailCutoff_bounds (R r : ℝ) : 0 ≤ tailCutoff R r ∧ tailCutoff R r ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem tailCutoff_zero (R r : ℝ) (h : r ≤ R) : tailCutoff R r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [h])

theorem tailCutoff_one (R r : ℝ) (h : R+1 ≤ r) : tailCutoff R r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [h])

theorem tailCutoff_tsupport (R : ℝ) : tsupport (tailCutoff R) ⊆ Ici R := by
  apply closure_minimal _ isClosed_Ici
  intro r hr
  by_contra h
  have he : tailCutoff R r = 0 := tailCutoff_zero R r (le_of_not_ge h)
  exact hr he

theorem tailCutoff_deriv_tsupport (R : ℝ) : tsupport (deriv (tailCutoff R)) ⊆ Icc R (R+1) := by
  apply closure_minimal _ isClosed_Icc
  intro r hr
  by_contra hp
  have hh : r < R ∨ R+1 < r := by
    simp only [Set.mem_Icc,not_and_or,not_le] at hp
    exact hp
  rcases hh with hleft | hright
  · have he : tailCutoff R =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hleft] with t ht
      exact tailCutoff_zero R t ht.le
    exact hr (by simpa only [deriv_const] using he.deriv_eq)
  · have he : tailCutoff R =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hright] with t ht
      exact tailCutoff_one R t ht.le
    exact hr (by simpa only [deriv_const] using he.deriv_eq)

theorem tailCutoff_hasCompactSupport_deriv (R : ℝ) : HasCompactSupport (deriv (tailCutoff R)) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tailCutoff_deriv_tsupport R)

theorem tailCutoff_deriv_bounded (R : ℝ) :
    ∃ B > (0 : ℝ), ∀ r : ℝ, |deriv (tailCutoff R) r| ≤ B := by
  have hc := (tailCutoff_contDiff R).continuous_deriv (by simp)
  obtain ⟨B,hB⟩ := (tailCutoff_hasCompactSupport_deriv R).exists_bound_of_continuous hc
  refine ⟨max B 0+1,by positivity,?_⟩
  intro r
  have hh := hB r
  rw [Real.norm_eq_abs] at hh
  linarith only [hh,le_max_left B 0]


def tailWeight (R c N r : ℝ) : ℝ := tailCutoff R r * truncatedExp c N r

theorem tailWeight_contDiff (R c N : ℝ) : ContDiff ℝ ∞ (tailWeight R c N) :=
  (tailCutoff_contDiff R).mul (truncatedExp_contDiff c N)

theorem tailWeight_deriv (R c N r : ℝ) :
    deriv (tailWeight R c N) r =
      deriv (tailCutoff R) r * truncatedExp c N r +
      tailCutoff R r * truncatedExpDerivative c N r := by
  exact (((tailCutoff_contDiff R).differentiable (by simp) r).hasDerivAt.mul
    (truncatedExp_hasDerivAt c N r)).deriv

theorem tailWeight_tsupport (R c N : ℝ) : tsupport (tailWeight R c N) ⊆ Ici R :=
  (tsupport_mul_subset_left (f := tailCutoff R) (g := truncatedExp c N)).trans (tailCutoff_tsupport R)

theorem tailWeight_bound (R c N r : ℝ) : |tailWeight R c N r| ≤ Real.exp N := by
  have hc := tailCutoff_bounds R r
  have hw := truncatedExp_pos c N r
  have hb := truncatedExp_le_level c N r
  rw [tailWeight,abs_of_nonneg (mul_nonneg hc.1 hw.le)]
  nlinarith only [hc.2,hw.le,hb]

theorem tailWeight_log_derivative_bound (R c N r : ℝ) (hc : 0 ≤ c) :
    |tailCutoff R r * truncatedExpDerivative c N r| ≤ c*|tailWeight R c N r| := by
  have hχ := tailCutoff_bounds R r
  have hw := truncatedExp_pos c N r
  have hd := truncatedExp_derivative_bounds c N r hc
  rw [abs_of_nonneg (mul_nonneg hχ.1 hd.1),tailWeight,abs_of_nonneg (mul_nonneg hχ.1 hw.le)]
  have hm := mul_le_mul_of_nonneg_left hd.2 hχ.1
  nlinarith only [hm]

theorem tailWeight_cutoff_derivative_bound (R c N B r : ℝ) (hc : 0 ≤ c)
    (hB : 0 ≤ B) (hb : ∀ t : ℝ, |deriv (tailCutoff R) t| ≤ B) :
    |deriv (tailCutoff R) r * truncatedExp c N r| ≤ B*Real.exp (c*(R+1)) := by
  by_cases hz : deriv (tailCutoff R) r = 0
  · rw [hz,zero_mul,abs_zero]
    positivity
  · have hs : r ∈ tsupport (deriv (tailCutoff R)) := subset_tsupport _ hz
    have hr := (tailCutoff_deriv_tsupport R hs).2
    have hexp : Real.exp (c*r) ≤ Real.exp (c*(R+1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr hc)
    have hw := truncatedExp_le_exp c N r
    have hp := truncatedExp_pos c N r
    rw [abs_mul,abs_of_pos hp]
    exact mul_le_mul (hb r) (hw.trans hexp) hp.le hB

section ScalarLp
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scalar_memLp_with_norm (μ : Measure ℝ) (u : Lp E 2 μ)
    (χ : ℝ → ℝ) (hχ : AEStronglyMeasurable χ μ) (B : ℝ)
    (hb : ∀ᵐ r : ℝ ∂μ, |χ r| ≤ B) :
    ∃ v : Lp E 2 μ, (fun r => v r) =ᵐ[μ] (fun r => χ r • u r) ∧ ‖v‖ ≤ B*‖u‖ := by
  have hm : MemLp (fun r => χ r • u r) 2 μ :=
    (Lp.memLp u).of_le_mul (hχ.smul (Lp.aestronglyMeasurable u)) (by
      filter_upwards [hb] with r hr
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  let v := hm.toLp (fun r => χ r • u r)
  have hv : (fun r => v r) =ᵐ[μ] fun r => χ r • u r := hm.coeFn_toLp
  refine ⟨v,hv,?_⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hv,hb] with r hr hbr
  rw [hr,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hbr (norm_nonneg _)

end ScalarLp

section LocalizedHalfGraph
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem localized_half_graph (T : E →ₗ.[ℝ] E)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Ioi (0 : ℝ))
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ r, |χ r| ≤ B) (hd : ∀ r, |deriv χ r| ≤ D)
    (u ut uw : HalfL2 E) (hu : HalfWeak E u ut)
    (hg : ∀ᵐ r : ℝ ∂HalfMeasure, (u r,uw r) ∈ T.graph) :
    ∃ U UT UW : TimeL2 E,
      Task0606GenericRegularity.WeakTimeDerivative E U UT ∧
      (∀ᵐ r : ℝ ∂(volume : Measure ℝ), (U r,UW r) ∈ T.graph) ∧
      ((fun r => U r) =ᵐ[volume] fun r => if 0 < r then χ r • u r else 0) ∧
      ((fun r => UT r) =ᵐ[volume] fun r =>
        if 0 < r then χ r • ut r + deriv χ r • u r else 0) ∧
      ((fun r => UW r) =ᵐ[volume] fun r => if 0 < r then χ r • uw r else 0) := by
  obtain ⟨Z,J,hZ,hJ⟩ := positive_time_restriction_zero_extension E
  obtain ⟨M,hMn,hM⟩ := scalar_time_multiplier E χ hχ.continuous.measurable B hB hb
  obtain ⟨Md,hMdn,hMd⟩ := scalar_time_multiplier E (deriv χ)
    (hχ.continuous_deriv (by simp)).measurable D hD hd
  let U := M (Z u)
  let UT := M (Z ut)+Md (Z u)
  let UW := M (Z uw)
  have hU : (fun r => U r) =ᵐ[volume] fun r => if 0 < r then χ r • u r else 0 := by
    filter_upwards [hM (Z u),hZ u] with r hr hz
    change M (Z u) r = _
    rw [hr,hz]
    split_ifs <;> simp only [smul_zero]
  have hUT : (fun r => UT r) =ᵐ[volume] fun r =>
      if 0 < r then χ r • ut r + deriv χ r • u r else 0 := by
    filter_upwards [Lp.coeFn_add (M (Z ut)) (Md (Z u)),hM (Z ut),hMd (Z u),hZ ut,hZ u]
      with r ha hm hmd hzt hzu
    change (M (Z ut)+Md (Z u)) r = _
    rw [ha]
    simp only [Pi.add_apply]
    rw [hm,hmd,hzt,hzu]
    split_ifs <;> simp only [smul_zero,add_zero]
  have hUW : (fun r => UW r) =ᵐ[volume] fun r => if 0 < r then χ r • uw r else 0 := by
    filter_upwards [hM (Z uw),hZ uw] with r hr hz
    change M (Z uw) r = _
    rw [hr,hz]
    split_ifs <;> simp only [smul_zero]
  have hw := half_localized_to_whole E χ hχ hs u ut hu U UT hU hUT
  have hge : ∀ᵐ r : ℝ ∂(volume : Measure ℝ), (U r,UW r) ∈ T.graph := by
    have hh := (ae_restrict_iff' isOpen_Ioi.measurableSet).mp hg
    filter_upwards [hh,hU,hUW] with r hr hUr hWr
    rw [hUr,hWr]
    by_cases hp : 0 < r
    · rw [if_pos hp,if_pos hp]
      exact T.graph.smul_mem (χ r) (hr hp)
    · rw [if_neg hp,if_neg hp]
      exact T.graph.zero_mem
  exact ⟨U,UT,UW,hw,hge,hU,hUT,hUW⟩

end LocalizedHalfGraph

section LpConstruction
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem lp_of_ae_norm_bound (μ : Measure ℝ) (f : ℝ → E)
    (hf : AEStronglyMeasurable f μ) (u : Lp E 2 μ) (B : ℝ)
    (hb : ∀ᵐ r : ℝ ∂μ, ‖f r‖ ≤ B*‖u r‖) :
    ∃ v : Lp E 2 μ, (fun r => v r) =ᵐ[μ] f ∧ ‖v‖ ≤ B*‖u‖ := by
  have hm : MemLp f 2 μ := (Lp.memLp u).of_le_mul hf hb
  let v := hm.toLp f
  have hv : (fun r => v r) =ᵐ[μ] f := hm.coeFn_toLp
  refine ⟨v,hv,?_⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hv,hb] with r hr hbr
  rw [hr]
  exact hbr

theorem zeroExtension_norm
    (Z : HalfL2 E →L[ℝ] TimeL2 E)
    (hZ : ∀ u : HalfL2 E, (fun r => Z u r) =ᵐ[volume]
      fun r => if 0 < r then u r else 0) (u : HalfL2 E) : ‖Z u‖ = ‖u‖ := by
  have he : (fun r => Z u r) =ᵐ[volume] (Ioi (0 : ℝ)).indicator (fun r => u r) := hZ u
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae he,
    eLpNorm_indicator_eq_eLpNorm_restrict isOpen_Ioi.measurableSet]

end LpConstruction

section WeightedLimit
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def truncatedHalfValue (c : ℝ) (N : ℕ) (u : HalfL2 E) : HalfL2 E :=
  Classical.choose (scalar_memLp_with_norm E HalfMeasure u (truncatedExp c (N : ℝ))
    (truncatedExp_contDiff c (N : ℝ)).continuous.aestronglyMeasurable
    (Real.exp (N : ℝ)) (Eventually.of_forall fun r => by
      rw [abs_of_pos (truncatedExp_pos c (N : ℝ) r)]
      exact truncatedExp_le_level c (N : ℝ) r))

theorem truncatedHalfValue_ae (c : ℝ) (N : ℕ) (u : HalfL2 E) :
    (fun r => truncatedHalfValue E c N u r) =ᵐ[HalfMeasure]
      (fun r => truncatedExp c (N : ℝ) r • u r) :=
  (Classical.choose_spec (scalar_memLp_with_norm E HalfMeasure u (truncatedExp c (N : ℝ))
    (truncatedExp_contDiff c (N : ℝ)).continuous.aestronglyMeasurable
    (Real.exp (N : ℝ)) (Eventually.of_forall fun r => by
      rw [abs_of_pos (truncatedExp_pos c (N : ℝ) r)]
      exact truncatedExp_le_level c (N : ℝ) r))).1

theorem uniform_exponential_memLp (c : ℝ) (u : HalfL2 E) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ N : ℕ, ‖truncatedHalfValue E c N u‖ ≤ B) :
    ∃ v : HalfL2 E, ((fun r => v r) =ᵐ[HalfMeasure] fun r => Real.exp (c*r) • u r) ∧ ‖v‖ ≤ B := by
  let f : ℕ → ℝ → E := fun N r => truncatedExp c (N : ℝ) r • u r
  let g : ℝ → E := fun r => Real.exp (c*r) • u r
  have hf (N : ℕ) : MemLp (f N) 2 HalfMeasure :=
    (memLp_congr_ae (truncatedHalfValue_ae E c N u)).mp (Lp.memLp (truncatedHalfValue E c N u))
  have hn (N : ℕ) : ‖(hf N).toLp (f N)‖ ≤ B := by
    have he : (hf N).toLp (f N) = truncatedHalfValue E c N u := by
      apply Lp.ext
      exact (hf N).coeFn_toLp.trans (truncatedHalfValue_ae E c N u).symm
    rw [he]
    exact hb N
  have hg : AEStronglyMeasurable g HalfMeasure :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).smul
      (Lp.aestronglyMeasurable u)
  have ht : ∀ᵐ r : ℝ ∂HalfMeasure, Tendsto (fun N => f N r) atTop (𝓝 (g r)) :=
    Eventually.of_forall fun r => (truncatedExp_tendsto c r).smul tendsto_const_nhds
  obtain ⟨hm,hbound⟩ := memLp_limit_of_uniform_L2_bound HalfMeasure f g B hB hf hg ht hn
  exact ⟨hm.toLp g,hm.coeFn_toLp,hbound⟩

theorem weighted_half_graph_of_uniform_bounds (T : E →ₗ.[ℝ] E) (c : ℝ) (hc : 0 ≤ c)
    (u ut uw : HalfL2 E) (hu : HalfWeak E u ut)
    (hg : ∀ᵐ r : ℝ ∂HalfMeasure, (u r,uw r) ∈ T.graph)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ N : ℕ, ‖truncatedHalfValue E c N u‖ + ‖truncatedHalfValue E c N ut‖ +
      ‖truncatedHalfValue E c N uw‖ ≤ B) :
    ∃ v vt vw : HalfL2 E, HalfWeak E v vt ∧
      (∀ᵐ r : ℝ ∂HalfMeasure, (v r,vw r) ∈ T.graph) ∧
      (∀ᵐ r : ℝ ∂HalfMeasure, v r = Real.exp (c*r) • u r ∧
        vt r = Real.exp (c*r) • (ut r+c•u r) ∧ vw r = Real.exp (c*r) • uw r) ∧
      ‖v‖+‖vt‖+‖vw‖ ≤ (3+c)*B := by
  have hb1 (N : ℕ) : ‖truncatedHalfValue E c N u‖ ≤ B := by
    have h := hb N
    nlinarith only [h,norm_nonneg (truncatedHalfValue E c N ut),norm_nonneg (truncatedHalfValue E c N uw)]
  have hb2 (N : ℕ) : ‖truncatedHalfValue E c N ut‖ ≤ B := by
    have h := hb N
    nlinarith only [h,norm_nonneg (truncatedHalfValue E c N u),norm_nonneg (truncatedHalfValue E c N uw)]
  have hb3 (N : ℕ) : ‖truncatedHalfValue E c N uw‖ ≤ B := by
    have h := hb N
    nlinarith only [h,norm_nonneg (truncatedHalfValue E c N u),norm_nonneg (truncatedHalfValue E c N ut)]
  obtain ⟨v,hv,hnv⟩ := uniform_exponential_memLp E c u B hB hb1
  obtain ⟨vdt,hvdt,hnvdt⟩ := uniform_exponential_memLp E c ut B hB hb2
  obtain ⟨vw,hvw,hnvw⟩ := uniform_exponential_memLp E c uw B hB hb3
  let vt := vdt+c•v
  have hd (r : ℝ) : deriv (fun t : ℝ => Real.exp (c*t)) r = c*Real.exp (c*r) := by
    convert (((hasDerivAt_id r).const_mul c).exp).deriv using 1 <;> simp only [id_eq,mul_one]; ring
  have hvt : (fun r => vt r) =ᵐ[HalfMeasure] fun r =>
      Real.exp (c*r) • ut r + (c*Real.exp (c*r)) • u r := by
    filter_upwards [Lp.coeFn_add vdt (c•v),Lp.coeFn_smul c v,hv,hvdt] with r ha hs hv' hvdt'
    change (vdt+c•v) r = _
    rw [ha]
    simp only [Pi.add_apply]
    rw [hs]
    simp only [Pi.smul_apply]
    rw [hv',hvdt',smul_smul]
  have hw := half_weak_product E (fun t : ℝ => Real.exp (c*t)) (by fun_prop)
    u ut v vt hu hv (by simpa only [hd] using hvt)
  have hgraph : ∀ᵐ r : ℝ ∂HalfMeasure, (v r,vw r) ∈ T.graph := by
    filter_upwards [hv,hvw,hg] with r hvr hvwr hgr
    rw [hvr,hvwr]
    exact T.graph.smul_mem (Real.exp (c*r)) hgr
  refine ⟨v,vt,vw,hw,hgraph,?_,?_⟩
  · filter_upwards [hv,hvw,hvt] with r hvr hvwr hvtr
    refine ⟨hvr,?_,hvwr⟩
    rw [hvtr,smul_add,smul_smul,mul_comm c (Real.exp (c*r))]
  · have htri := norm_add_le vdt (c•v)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc] at htri
    have hmul := mul_le_mul_of_nonneg_left hnv hc
    change ‖v‖+‖vdt+c•v‖+‖vw‖ ≤ _
    nlinarith only [hnv,hnvdt,hnvw,htri,hmul]

end WeightedLimit

theorem tailWeight_le_exponential (R c N r : ℝ) : |tailWeight R c N r| ≤ Real.exp (c*r) := by
  have hc := tailCutoff_bounds R r
  have hw := truncatedExp_pos c N r
  have hb := truncatedExp_le_exp c N r
  rw [tailWeight,abs_of_nonneg (mul_nonneg hc.1 hw.le)]
  nlinarith only [hc.2,hw.le,hb]

theorem tailWeight_deriv_global_bound (R c N B r : ℝ) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hb : ∀ t, |deriv (tailCutoff R) t| ≤ B) :
    |deriv (tailWeight R c N) r| ≤ (B+c)*Real.exp N := by
  rw [tailWeight_deriv]
  have h1 : |deriv (tailCutoff R) r * truncatedExp c N r| ≤ B*Real.exp N := by
    rw [abs_mul,abs_of_pos (truncatedExp_pos c N r)]
    exact mul_le_mul (hb r) (truncatedExp_le_level c N r) (truncatedExp_pos c N r).le hB
  have h2 : |tailCutoff R r * truncatedExpDerivative c N r| ≤ c*Real.exp N :=
    (tailWeight_log_derivative_bound R c N r hc).trans
      (mul_le_mul_of_nonneg_left (tailWeight_bound R c N r) hc)
  have ht := abs_add_le (deriv (tailCutoff R) r * truncatedExp c N r)
    (tailCutoff R r * truncatedExpDerivative c N r)
  nlinarith only [h1,h2,ht]

section TailGraph
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem tailWeight_graph (T : E →ₗ.[ℝ] E) (R c N B : ℝ) (hR : 0 < R)
    (hc : 0 ≤ c) (hB : 0 ≤ B) (hb : ∀ t, |deriv (tailCutoff R) t| ≤ B)
    (u ut uw : HalfL2 E) (hu : HalfWeak E u ut)
    (hg : ∀ᵐ r : ℝ ∂HalfMeasure, (u r,uw r) ∈ T.graph) :
    ∃ U UT UW : TimeL2 E,
      Task0606GenericRegularity.WeakTimeDerivative E U UT ∧
      (∀ᵐ r : ℝ ∂(volume : Measure ℝ), (U r,UW r) ∈ T.graph) ∧
      ((fun r => U r) =ᵐ[volume] fun r => if 0 < r then tailWeight R c N r • u r else 0) ∧
      ((fun r => UT r) =ᵐ[volume] fun r => if 0 < r then
        tailWeight R c N r • ut r + deriv (tailWeight R c N) r • u r else 0) ∧
      ((fun r => UW r) =ᵐ[volume] fun r => if 0 < r then tailWeight R c N r • uw r else 0) := by
  apply localized_half_graph E T (tailWeight R c N) (tailWeight_contDiff R c N)
    (fun r hr => lt_of_lt_of_le hR (tailWeight_tsupport R c N hr))
    (Real.exp N) ((B+c)*Real.exp N) (by positivity) (by positivity)
    (tailWeight_bound R c N) (fun r => tailWeight_deriv_global_bound R c N B r hc hB hb)
    u ut uw hu hg

end TailGraph

section TailForcing
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem tail_forcing_terms (R c N B σ : ℝ) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hb : ∀ t, |deriv (tailCutoff R) t| ≤ B) (hσ : |σ| = 1)
    (u f fw : HalfL2 E)
    (hfw : ∀ᵐ r : ℝ ∂HalfMeasure, fw r = Real.exp (c*r) • f r) :
    ∃ GF GC : TimeL2 E,
      ((fun r => GF r) =ᵐ[volume] fun r => if 0 < r then tailWeight R c N r • f r else 0) ∧
      ((fun r => GC r) =ᵐ[volume] fun r => if 0 < r then
        (σ * deriv (tailCutoff R) r * truncatedExp c N r) • u r else 0) ∧
      ‖GF‖ ≤ ‖fw‖ ∧ ‖GC‖ ≤ (B*Real.exp (c*(R+1)))*‖u‖ := by
  obtain ⟨Z,J,hZ,hJ⟩ := positive_time_restriction_zero_extension E
  let rawF : ℝ → E := fun r => tailWeight R c N r • Z f r
  have hmF : AEStronglyMeasurable rawF volume :=
    (tailWeight_contDiff R c N).continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (Z f))
  have hFw := (ae_restrict_iff' isOpen_Ioi.measurableSet).mp hfw
  have hbF : ∀ᵐ r : ℝ ∂(volume : Measure ℝ), ‖rawF r‖ ≤ 1*‖Z fw r‖ := by
    filter_upwards [hZ f,hZ fw,hFw] with r hz hzw hfr
    dsimp only [rawF]
    rw [hz,hzw]
    by_cases hp : 0 < r
    · rw [if_pos hp,if_pos hp,hfr hp,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _),one_mul]
      exact mul_le_mul_of_nonneg_right (tailWeight_le_exponential R c N r) (norm_nonneg _)
    · simp only [if_neg hp,smul_zero,norm_zero,mul_zero,le_refl]
  obtain ⟨GF,hGF,hnGF⟩ := lp_of_ae_norm_bound E volume rawF hmF (Z fw) 1 hbF
  have hGF' : (fun r => GF r) =ᵐ[volume] fun r => if 0 < r then tailWeight R c N r • f r else 0 := by
    filter_upwards [hGF,hZ f] with r hg hz
    rw [hg]
    dsimp only [rawF]
    rw [hz]
    split_ifs <;> simp only [smul_zero]
  let K := B*Real.exp (c*(R+1))
  let k : ℝ → ℝ := fun r => σ * deriv (tailCutoff R) r * truncatedExp c N r
  have hk : AEStronglyMeasurable k volume :=
    (continuous_const.mul ((tailCutoff_contDiff R).continuous_deriv (by simp)) |>.mul
      (truncatedExp_contDiff c N).continuous).aestronglyMeasurable
  have hbk : ∀ᵐ r : ℝ ∂(volume : Measure ℝ), |k r| ≤ K := Eventually.of_forall fun r => by
    dsimp only [k,K]
    rw [mul_assoc,abs_mul,hσ,one_mul]
    exact tailWeight_cutoff_derivative_bound R c N B r hc hB hb
  obtain ⟨GC,hGC,hnGC⟩ := scalar_memLp_with_norm E volume (Z u) k hk K hbk
  have hGC' : (fun r => GC r) =ᵐ[volume] fun r => if 0 < r then
      (σ * deriv (tailCutoff R) r * truncatedExp c N r) • u r else 0 := by
    filter_upwards [hGC,hZ u] with r hg hz
    rw [hg,hz]
    split_ifs <;> simp only [k,smul_zero]
  have hnf : ‖GF‖ ≤ ‖fw‖ := by
    simpa only [one_mul,zeroExtension_norm E Z hZ fw] using hnGF
  have hnc : ‖GC‖ ≤ K*‖u‖ := by
    simpa only [zeroExtension_norm E Z hZ u] using hnGC
  exact ⟨GF,GC,hGF',hGC',hnf,hnc⟩

end TailForcing

section SmallTailTerms
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem tail_log_term (R c N σ : ℝ) (hc : 0 ≤ c) (hσ : |σ| = 1)
    (u : HalfL2 E) (U : TimeL2 E)
    (hU : (fun r => U r) =ᵐ[volume] fun r => if 0 < r then tailWeight R c N r • u r else 0) :
    ∃ H : TimeL2 E,
      ((fun r => H r) =ᵐ[volume] fun r => if 0 < r then
        (σ*tailCutoff R r*truncatedExpDerivative c N r) • u r else 0) ∧ ‖H‖ ≤ c*‖U‖ := by
  obtain ⟨Z,J,hZ,hJ⟩ := positive_time_restriction_zero_extension E
  let k : ℝ → ℝ := fun r => σ*tailCutoff R r*truncatedExpDerivative c N r
  have hd : Continuous (truncatedExpDerivative c N) := by
    unfold truncatedExpDerivative
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro r; positivity
  have hk : Continuous k := (continuous_const.mul (tailCutoff_contDiff R).continuous).mul hd
  let rawH : ℝ → E := fun r => k r • Z u r
  have hm : AEStronglyMeasurable rawH volume := hk.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (Z u))
  have hb : ∀ᵐ r : ℝ ∂(volume : Measure ℝ), ‖rawH r‖ ≤ c*‖U r‖ := by
    filter_upwards [hZ u,hU] with r hz hu
    dsimp only [rawH]
    rw [hz,hu]
    by_cases hp : 0 < r
    · rw [if_pos hp,if_pos hp,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      have hh : |k r| ≤ c*|tailWeight R c N r| := by
        dsimp only [k]
        rw [mul_assoc,abs_mul,hσ,one_mul]
        exact tailWeight_log_derivative_bound R c N r hc
      have ht := mul_le_mul_of_nonneg_right hh (norm_nonneg (u r))
      nlinarith only [ht]
    · simp only [if_neg hp,smul_zero,norm_zero,mul_zero,le_refl]
  obtain ⟨H,hH,hnH⟩ := lp_of_ae_norm_bound E volume rawH hm U c hb
  refine ⟨H,?_,hnH⟩
  filter_upwards [hH,hZ u] with r hr hz
  rw [hr]
  dsimp only [rawH]
  rw [hz]
  split_ifs <;> simp only [k,smul_zero]

theorem tail_lower_term (R c N ε : ℝ) (hε : 0 ≤ ε)
    (V : ℝ → E →L[ℝ] E) (hV : AEStronglyMeasurable V HalfMeasure)
    (htail : ∀ᵐ r : ℝ ∂HalfMeasure, R ≤ r → ‖V r‖ ≤ ε)
    (u : HalfL2 E) (U : TimeL2 E)
    (hU : (fun r => U r) =ᵐ[volume] fun r => if 0 < r then tailWeight R c N r • u r else 0) :
    ∃ W : TimeL2 E,
      ((fun r => W r) =ᵐ[volume] fun r => if 0 < r then
        -(tailWeight R c N r • V r (u r)) else 0) ∧ ‖W‖ ≤ ε*‖U‖ := by
  let Ve : ℝ → E →L[ℝ] E := (Ioi (0 : ℝ)).indicator V
  have hVe : AEStronglyMeasurable Ve volume :=
    (aestronglyMeasurable_indicator_iff isOpen_Ioi.measurableSet).mpr hV
  let rawW : ℝ → E := fun r => -(Ve r (U r))
  have hEval : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have hm : AEStronglyMeasurable rawW volume :=
    (hEval.comp_aestronglyMeasurable (hVe.prodMk (Lp.aestronglyMeasurable U))).neg
  have htail' := (ae_restrict_iff' isOpen_Ioi.measurableSet).mp htail
  have hb : ∀ᵐ r : ℝ ∂(volume : Measure ℝ), ‖rawW r‖ ≤ ε*‖U r‖ := by
    filter_upwards [hU,htail'] with r hu ht
    dsimp only [rawW,Ve]
    rw [norm_neg]
    by_cases hp : 0 < r
    · rw [Set.indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hp)]
      by_cases hRr : R ≤ r
      · exact ((V r).le_opNorm (U r)).trans (mul_le_mul_of_nonneg_right (ht hp hRr) (norm_nonneg _))
      · have hz : U r = 0 := by
          rw [hu,if_pos hp,tailWeight,tailCutoff_zero R r (le_of_not_ge hRr),zero_mul,zero_smul]
        rw [hz,map_zero,norm_zero,mul_zero]
    · rw [Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hp)]
      simp only [ContinuousLinearMap.zero_apply,norm_zero]
      positivity
  obtain ⟨W,hW,hnW⟩ := lp_of_ae_norm_bound E volume rawW hm U ε hb
  refine ⟨W,?_,hnW⟩
  filter_upwards [hW,hU] with r hw hu
  rw [hw]
  dsimp only [rawW,Ve]
  by_cases hp : 0 < r
  · rw [if_pos hp,Set.indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hp),hu,if_pos hp,map_smul]
  · rw [if_neg hp,Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hp)]
    simp only [ContinuousLinearMap.zero_apply,neg_zero]

end SmallTailTerms

section TailIdentity
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem pointwise_tail_equation (σ b χ dχ w dw : ℝ) (u ut uw vu f : E)
    (he : σ•ut+uw+b•u+vu = f) :
    (χ*w)•f+(σ*dχ*w)•u+(σ*χ*dw)•u-(χ*w)•vu =
      σ•((χ*w)•ut+(dχ*w+χ*dw)•u)+(χ*w)•uw+b•((χ*w)•u) := by
  rw [← he]
  all_goals module

theorem tail_equation_identity (R c N σ b : ℝ)
    (V : ℝ → E →L[ℝ] E) (u ut uw f : HalfL2 E)
    (he : ∀ᵐ r : ℝ ∂HalfMeasure, σ•ut r+uw r+b•u r+V r (u r) = f r)
    (U UT UW GF GC H W : TimeL2 E)
    (hU : (fun r => U r) =ᵐ[volume] fun r => if 0 < r then tailWeight R c N r • u r else 0)
    (hUT : (fun r => UT r) =ᵐ[volume] fun r => if 0 < r then
      tailWeight R c N r • ut r+deriv (tailWeight R c N) r • u r else 0)
    (hUW : (fun r => UW r) =ᵐ[volume] fun r => if 0 < r then tailWeight R c N r • uw r else 0)
    (hGF : (fun r => GF r) =ᵐ[volume] fun r => if 0 < r then tailWeight R c N r • f r else 0)
    (hGC : (fun r => GC r) =ᵐ[volume] fun r => if 0 < r then
      (σ*deriv (tailCutoff R) r*truncatedExp c N r)•u r else 0)
    (hH : (fun r => H r) =ᵐ[volume] fun r => if 0 < r then
      (σ*tailCutoff R r*truncatedExpDerivative c N r)•u r else 0)
    (hW : (fun r => W r) =ᵐ[volume] fun r => if 0 < r then
      -(tailWeight R c N r • V r (u r)) else 0) :
    (GF+GC)+H+W = σ•UT+UW+b•U := by
  apply Lp.ext
  have he' := (ae_restrict_iff' isOpen_Ioi.measurableSet).mp he
  filter_upwards [he',hU,hUT,hUW,hGF,hGC,hH,hW,
    Lp.coeFn_add (GF+GC+H) W,Lp.coeFn_add (GF+GC) H,Lp.coeFn_add GF GC,
    Lp.coeFn_add (σ•UT+UW) (b•U),Lp.coeFn_add (σ•UT) UW,Lp.coeFn_smul σ UT,Lp.coeFn_smul b U]
    with r her hur htr hwr hfr hcr hhr hvr ha1 ha2 ha3 hb1 hb2 hs1 hs2
  simp only [Pi.add_apply,Pi.smul_apply] at ha1 ha2 ha3 hb1 hb2 hs1 hs2
  rw [ha1,ha2,ha3,hb1,hb2,hs1,hs2,hur,htr,hwr,hfr,hcr,hhr,hvr]
  by_cases hp : 0 < r
  · simp only [if_pos hp]
    rw [tailWeight_deriv]
    simpa only [tailWeight,sub_eq_add_neg] using pointwise_tail_equation E σ b
      (tailCutoff R r) (deriv (tailCutoff R) r) (truncatedExp c N r)
      (truncatedExpDerivative c N r) (u r) (ut r) (uw r) (V r (u r)) (f r) (her hp)
  · simp only [if_neg hp,smul_zero,add_zero,zero_add,neg_zero]

end TailIdentity

section UniformTail
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem uniform_tail_graph_bound (T : E →ₗ.[ℝ] E) (σ b gap R c ε B : ℝ)
    (hgap : 0 < gap) (hR : 0 < R) (hc : 0 ≤ c) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hb : ∀ t, |deriv (tailCutoff R) t| ≤ B) (hσ : σ = 1 ∨ σ = -1)
    (hsmall : c+ε < gap) (hinv : ConstantEndInverse E T σ b gap)
    (V : ℝ → E →L[ℝ] E) (hV : AEStronglyMeasurable V HalfMeasure)
    (htail : ∀ᵐ r : ℝ ∂HalfMeasure, R ≤ r → ‖V r‖ ≤ ε) :
    ∃ C > (0 : ℝ), ∀ u ut uw f fw : HalfL2 E,
      HalfWeak E u ut → (∀ᵐ r : ℝ ∂HalfMeasure, (u r,uw r) ∈ T.graph) →
      (∀ᵐ r : ℝ ∂HalfMeasure, σ•ut r+uw r+b•u r+V r (u r) = f r) →
      (∀ᵐ r : ℝ ∂HalfMeasure, fw r = Real.exp (c*r)•f r) →
      ∀ N : ℕ, ∃ U UT UW : TimeL2 E,
        ((fun r => U r) =ᵐ[volume] fun r => if 0 < r then tailWeight R c (N : ℝ) r • u r else 0) ∧
        ((fun r => UT r) =ᵐ[volume] fun r => if 0 < r then
          tailWeight R c (N : ℝ) r • ut r+deriv (tailWeight R c (N : ℝ)) r • u r else 0) ∧
        ((fun r => UW r) =ᵐ[volume] fun r => if 0 < r then tailWeight R c (N : ℝ) r • uw r else 0) ∧
        ‖U‖+‖UT‖+‖UW‖ ≤ C*(‖u‖+‖fw‖) := by
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨Ca,hCa,ha⟩ := weighted_tail_absorption E T σ b gap c ε hgap hc hε hsmall hinv
  let K := B*Real.exp (c*(R+1))
  have hK : 0 ≤ K := mul_nonneg hB (Real.exp_pos _).le
  refine ⟨Ca*(K+1),mul_pos hCa (by positivity),?_⟩
  intro u ut uw f fw hu hg he hfw N
  obtain ⟨U,UT,UW,hwU,hgU,hU,hUT,hUW⟩ := tailWeight_graph E T R c (N : ℝ) B hR hc hB hb u ut uw hu hg
  obtain ⟨GF,GC,hGF,hGC,hnGF,hnGC⟩ := tail_forcing_terms E R c (N : ℝ) B σ hc hB hb hσabs u f fw hfw
  obtain ⟨H,hH,hnH⟩ := tail_log_term E R c (N : ℝ) σ hc hσabs u U hU
  obtain ⟨W,hW,hnW⟩ := tail_lower_term E R c (N : ℝ) ε hε V hV htail u U hU
  have heq := tail_equation_identity E R c (N : ℝ) σ b V u ut uw f he U UT UW GF GC H W hU hUT hUW hGF hGC hH hW
  have hnorm := ha U UT UW ((GF+GC)+H+W) (GF+GC) H W ⟨hwU,hgU,heq⟩ rfl hnH hnW
  have hG : ‖GF+GC‖ ≤ (K+1)*(‖u‖+‖fw‖) := by
    have ht := norm_add_le GF GC
    change ‖GC‖ ≤ K*‖u‖ at hnGC
    nlinarith only [ht,hnGF,hnGC,norm_nonneg u,norm_nonneg fw,mul_nonneg hK (norm_nonneg fw)]
  refine ⟨U,UT,UW,hU,hUT,hUW,?_⟩
  have hm := mul_le_mul_of_nonneg_left hG hCa.le
  nlinarith only [hnorm,hm]

end UniformTail

def bodyWeight (R c N r : ℝ) : ℝ := (1-tailCutoff R r)*truncatedExp c N r

theorem bodyWeight_bound (R c N r : ℝ) (hc : 0 ≤ c) :
    |bodyWeight R c N r| ≤ Real.exp (c*(R+1)) := by
  have hχ := tailCutoff_bounds R r
  have hw := truncatedExp_pos c N r
  by_cases hr : r ≤ R+1
  · have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr hc)
    have ht := truncatedExp_le_exp c N r
    rw [bodyWeight,abs_of_nonneg (mul_nonneg (by linarith only [hχ.2]) hw.le)]
    nlinarith only [hχ.1,hw.le,ht,he]
  · rw [bodyWeight,tailCutoff_one R r (le_of_not_ge hr),sub_self,zero_mul,abs_zero]
    positivity

section BodyStrip
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem positiveRestriction_norm (J : TimeL2 E →L[ℝ] HalfL2 E)
    (hJ : ∀ U, (fun r => J U r) =ᵐ[HalfMeasure] fun r => U r) (U : TimeL2 E) : ‖J U‖ ≤ ‖U‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top U)
  rw [eLpNorm_congr_ae (hJ U)]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

theorem positiveRestriction_ae (J : TimeL2 E →L[ℝ] HalfL2 E)
    (hJ : ∀ U, (fun r => J U r) =ᵐ[HalfMeasure] fun r => U r)
    (U : TimeL2 E) (f : ℝ → E)
    (hU : (fun r => U r) =ᵐ[volume] fun r => if 0 < r then f r else 0) :
    (fun r => J U r) =ᵐ[HalfMeasure] f := by
  filter_upwards [hJ U,hU.restrict,ae_restrict_mem isOpen_Ioi.measurableSet] with r hj hu hp
  rw [hj,hu,if_pos (show 0 < r from hp)]

theorem bodyWeight_class (R c N : ℝ) (hc : 0 ≤ c) (u : HalfL2 E) :
    ∃ v : HalfL2 E, ((fun r => v r) =ᵐ[HalfMeasure] fun r => bodyWeight R c N r • u r) ∧
      ‖v‖ ≤ Real.exp (c*(R+1))*‖u‖ := by
  have hm : Continuous (bodyWeight R c N) :=
    (continuous_const.sub (tailCutoff_contDiff R).continuous).mul (truncatedExp_contDiff c N).continuous
  exact scalar_memLp_with_norm E HalfMeasure u (bodyWeight R c N) hm.aestronglyMeasurable
    (Real.exp (c*(R+1))) (Eventually.of_forall fun r => bodyWeight_bound R c N r hc)

theorem truncated_graph_bound_from_tail (R c B : ℝ) (N : ℕ) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hb : ∀ t, |deriv (tailCutoff R) t| ≤ B)
    (u ut uw : HalfL2 E) (U UT UW : TimeL2 E)
    (hU : (fun r => U r) =ᵐ[volume] fun r => if 0 < r then tailWeight R c (N : ℝ) r • u r else 0)
    (hUT : (fun r => UT r) =ᵐ[volume] fun r => if 0 < r then
      tailWeight R c (N : ℝ) r • ut r+deriv (tailWeight R c (N : ℝ)) r • u r else 0)
    (hUW : (fun r => UW r) =ᵐ[volume] fun r => if 0 < r then tailWeight R c (N : ℝ) r • uw r else 0) :
    ‖truncatedHalfValue E c N u‖+‖truncatedHalfValue E c N ut‖+‖truncatedHalfValue E c N uw‖ ≤
      (1+c)*(‖U‖+‖UT‖+‖UW‖)+
      (Real.exp (c*(R+1))+B*Real.exp (c*(R+1)))*(‖u‖+‖ut‖+‖uw‖) := by
  let A := Real.exp (c*(R+1))
  let K := B*A
  have hK : 0 ≤ K := mul_nonneg hB (Real.exp_pos _).le
  obtain ⟨Z,J,hZ,hJ⟩ := positive_time_restriction_zero_extension E
  obtain ⟨Bu,hBu,hnBu⟩ := bodyWeight_class E R c (N : ℝ) hc u
  obtain ⟨But,hBut,hnBut⟩ := bodyWeight_class E R c (N : ℝ) hc ut
  obtain ⟨Buw,hBuw,hnBuw⟩ := bodyWeight_class E R c (N : ℝ) hc uw
  let kd : ℝ → ℝ := fun r => deriv (tailCutoff R) r * truncatedExp c (N : ℝ) r
  have hkd : Continuous kd := ((tailCutoff_contDiff R).continuous_deriv (by simp)).mul
    (truncatedExp_contDiff c (N : ℝ)).continuous
  obtain ⟨D,hD,hnD⟩ := scalar_memLp_with_norm E volume (Z u) kd hkd.aestronglyMeasurable K
    (Eventually.of_forall fun r => tailWeight_cutoff_derivative_bound R c (N : ℝ) B r hc hB hb)
  have hD' : (fun r => D r) =ᵐ[volume] fun r => if 0 < r then kd r • u r else 0 := by
    filter_upwards [hD,hZ u] with r hd hz
    rw [hd,hz]
    split_ifs <;> simp only [smul_zero]
  obtain ⟨H,hH,hnH⟩ := tail_log_term E R c (N : ℝ) 1 hc (by norm_num) u U hU
  have hJU := positiveRestriction_ae E J hJ U _ hU
  have hJUT := positiveRestriction_ae E J hJ UT _ hUT
  have hJUW := positiveRestriction_ae E J hJ UW _ hUW
  have hJD := positiveRestriction_ae E J hJ D _ hD'
  have hJH := positiveRestriction_ae E J hJ H _ hH
  have eu : truncatedHalfValue E c N u = J U+Bu := by
    apply Lp.ext
    filter_upwards [truncatedHalfValue_ae E c N u,hJU,hBu,Lp.coeFn_add (J U) Bu]
      with r ht hj hb ha
    simp only [Pi.add_apply] at ha
    rw [ht,ha,hj,hb]
    dsimp only [tailWeight,bodyWeight]
    all_goals module
  have ew : truncatedHalfValue E c N uw = J UW+Buw := by
    apply Lp.ext
    filter_upwards [truncatedHalfValue_ae E c N uw,hJUW,hBuw,Lp.coeFn_add (J UW) Buw]
      with r ht hj hb ha
    simp only [Pi.add_apply] at ha
    rw [ht,ha,hj,hb]
    dsimp only [tailWeight,bodyWeight]
    all_goals module
  have et : truncatedHalfValue E c N ut = (J UT-J D-J H)+But := by
    apply Lp.ext
    filter_upwards [truncatedHalfValue_ae E c N ut,hJUT,hJD,hJH,hBut,
      Lp.coeFn_add (J UT-J D-J H) But,Lp.coeFn_sub (J UT-J D) (J H),Lp.coeFn_sub (J UT) (J D)]
      with r ht hj hd hh hbody ha hs1 hs2
    simp only [Pi.add_apply,Pi.sub_apply] at ha hs1 hs2
    rw [ht,ha,hs1,hs2,hj,hd,hh,hbody,tailWeight_deriv]
    dsimp only [tailWeight,bodyWeight,kd]
    all_goals module
  have nu : ‖truncatedHalfValue E c N u‖ ≤ ‖U‖+A*‖u‖ := by
    rw [eu]
    exact (norm_add_le _ _).trans (add_le_add (positiveRestriction_norm E J hJ U) hnBu)
  have nw : ‖truncatedHalfValue E c N uw‖ ≤ ‖UW‖+A*‖uw‖ := by
    rw [ew]
    exact (norm_add_le _ _).trans (add_le_add (positiveRestriction_norm E J hJ UW) hnBuw)
  have nt : ‖truncatedHalfValue E c N ut‖ ≤ ‖UT‖+K*‖u‖+c*‖U‖+A*‖ut‖ := by
    rw [et]
    have h1 := norm_add_le (J UT-J D-J H) But
    have h2 := norm_sub_le (J UT-J D) (J H)
    have h3 := norm_sub_le (J UT) (J D)
    have hr1 := positiveRestriction_norm E J hJ UT
    have hr2 := positiveRestriction_norm E J hJ D
    have hr3 := positiveRestriction_norm E J hJ H
    have hdn : ‖D‖ ≤ K*‖u‖ := by simpa only [zeroExtension_norm E Z hZ u] using hnD
    nlinarith only [h1,h2,h3,hr1,hr2,hr3,hdn,hnH,hnBut]
  change _ ≤ (1+c)*(‖U‖+‖UT‖+‖UW‖)+(A+K)*(‖u‖+‖ut‖+‖uw‖)
  nlinarith only [nu,nt,nw,mul_nonneg hc (norm_nonneg UT),mul_nonneg hc (norm_nonneg UW),
    mul_nonneg hK (norm_nonneg ut),mul_nonneg hK (norm_nonneg uw)]

end BodyStrip

section HalfGain
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def HalfExponentialGain (T : E →ₗ.[ℝ] E) (σ b c : ℝ) (V : ℝ → E →L[ℝ] E) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u ut uw f fw : HalfL2 E,
    HalfWeak E u ut → (∀ᵐ r : ℝ ∂HalfMeasure, (u r,uw r) ∈ T.graph) →
    (∀ᵐ r : ℝ ∂HalfMeasure, σ•ut r+uw r+b•u r+V r (u r) = f r) →
    (∀ᵐ r : ℝ ∂HalfMeasure, fw r = Real.exp (c*r)•f r) →
    ∃ v vt vw : HalfL2 E, HalfWeak E v vt ∧
      (∀ᵐ r : ℝ ∂HalfMeasure, (v r,vw r) ∈ T.graph) ∧
      (∀ᵐ r : ℝ ∂HalfMeasure, v r = Real.exp (c*r)•u r ∧
        vt r = Real.exp (c*r)•(ut r+c•u r) ∧ vw r = Real.exp (c*r)•uw r) ∧
      ‖v‖+‖vt‖+‖vw‖ ≤ C*(‖u‖+‖ut‖+‖uw‖+‖fw‖)

theorem half_gain_of_constantInverse (T : E →ₗ.[ℝ] E) (σ b gap : ℝ)
    (hgap : 0 < gap) (hσ : σ = 1 ∨ σ = -1) (hinv : ConstantEndInverse E T σ b gap)
    (c : ℝ) (hc : 0 ≤ c) (hcg : c < gap)
    (V : ℝ → E →L[ℝ] E) (hV : AEStronglyMeasurable V HalfMeasure)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ R > (0 : ℝ),
      ∀ᵐ r : ℝ ∂HalfMeasure, R ≤ r → ‖V r‖ ≤ ε) :
    HalfExponentialGain E T σ b c V := by
  let ε := (gap-c)/2
  have hε : 0 < ε := by dsimp only [ε]; linarith only [hcg]
  have hsmall : c+ε < gap := by dsimp only [ε]; linarith only [hcg]
  obtain ⟨R,hR,hVR⟩ := htail ε hε
  obtain ⟨B,hB,hχ⟩ := tailCutoff_deriv_bounded R
  obtain ⟨Ct,hCt,ht⟩ := uniform_tail_graph_bound E T σ b gap R c ε B hgap hR hc hε.le hB.le hχ hσ hsmall hinv V hV hVR
  let A := Real.exp (c*(R+1))
  let K := B*A
  let C := (1+c)*Ct+(A+K)
  have hA : 0 < A := Real.exp_pos _
  have hK : 0 ≤ K := mul_nonneg hB.le hA.le
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨(3+c)*C,mul_pos (by positivity) hC,?_⟩
  intro u ut uw f fw hu hg he hfw
  let I := ‖u‖+‖ut‖+‖uw‖+‖fw‖
  have hI : 0 ≤ I := by dsimp only [I]; positivity
  have huf : ‖u‖+‖fw‖ ≤ I := by dsimp only [I]; nlinarith only [norm_nonneg ut,norm_nonneg uw]
  have hgraphI : ‖u‖+‖ut‖+‖uw‖ ≤ I := by dsimp only [I]; linarith only [norm_nonneg fw]
  have htrunc (N : ℕ) : ‖truncatedHalfValue E c N u‖+‖truncatedHalfValue E c N ut‖+
      ‖truncatedHalfValue E c N uw‖ ≤ C*I := by
    obtain ⟨U,UT,UW,hU,hUT,hUW,hn⟩ := ht u ut uw f fw hu hg he hfw N
    have hbody := truncated_graph_bound_from_tail E R c B N hc hB.le hχ u ut uw U UT UW hU hUT hUW
    change _ ≤ (1+c)*(‖U‖+‖UT‖+‖UW‖)+(A+K)*(‖u‖+‖ut‖+‖uw‖) at hbody
    have htailI := hn.trans (mul_le_mul_of_nonneg_left huf hCt.le)
    have hm := mul_le_mul_of_nonneg_left htailI (by positivity : 0 ≤ 1+c)
    have hbI := mul_le_mul_of_nonneg_left hgraphI (by positivity : 0 ≤ A+K)
    apply hbody.trans
    calc
      _ ≤ (1+c)*(Ct*I)+(A+K)*I := add_le_add hm hbI
      _ = C*I := by dsimp only [C]; ring
  obtain ⟨v,vt,vw,hv,hg',he',hn⟩ := weighted_half_graph_of_uniform_bounds E T c hc
    u ut uw hu hg (C*I) (mul_nonneg hC.le hI) htrunc
  refine ⟨v,vt,vw,hv,hg',he',?_⟩
  simpa only [mul_assoc] using hn

end HalfGain

run_cmd mark "SECOND_ORIGINAL_BEGIN"

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 300000 in
theorem actual_halfGainData :
∀ (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hnu : 0 < (n : ℝ))
  (_hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
    (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
  (z₀ : Circle) (lambda : birthTargetResidueInterval m),
  birthTargetLowerResidue m < lambda.val →
  let K := SourceMarkedFamilyAlignment.sourceRepresentative m
  let E := H K (n : ℝ)
  let A := fun s : Bool => if s then
    SourceOriginalCollarGaugeNormalization.residueB m hm lambda
    else SourceOriginalCollarGaugeNormalization.referenceB m hm lambda.val
  let T := fun s : Bool =>
    minimalHessian K hnu z₀ (A s).form (A s).mem_su2 (A s).smooth
  let μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let L := Lp E 2 μ
  let Weak := fun (u v : L) =>
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioi (0 : ℝ) → ∀ b : E,
      (∫ r, deriv ψ r * inner ℝ b (u r) ∂μ) =
        -(∫ r, ψ r * inner ℝ b (v r) ∂μ)
  ∃ eta : ℝ, 0 < eta ∧
  ∀ (δ : ℝ), 0 < δ → δ < eta / 2 →
  ∀ (s : Bool) (σ : ℝ), (σ = 1 ∨ σ = -1) →
  let shift := if s then (0 : ℝ) else -δ
  let gap := if s then eta else δ
  ∀ (c : ℝ), 0 < c → c < gap →
  ∀ (V : ℝ → E →L[ℝ] E), AEStronglyMeasurable V μ →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ r : ℝ ∂μ, ‖V r‖ ≤ M) →
    (∀ ε : ℝ, 0 < ε → ∃ R > (0 : ℝ),
      ∀ᵐ r : ℝ ∂μ, R ≤ r → ‖V r‖ ≤ ε) →
  HalfExponentialGain E (T s) σ shift c V := by
  intro m hm n hnu hlarge z₀ lambda hlo
  dsimp only
  let K : Representative := sourceRepresentative m
  let E : Type := H K (n : ℝ)
  let T : Bool → (E →ₗ.[ℝ] E) := fun s : Bool => minimalHessian K hnu z₀ (endConnection m hm lambda s).form
    (endConnection m hm lambda s).mem_su2 (endConnection m hm lambda s).smooth
  have hdata := actual_shifted_lower_bounds m hm n hnu hlarge z₀ lambda hlo
  let eta : ℝ := Classical.choose hdata
  have heta : 0 < eta := (Classical.choose_spec hdata).1
  have hb := (Classical.choose_spec hdata).2
  refine ⟨eta,heta,?_⟩
  intro δ hδ hsmall s σ hσ c hc hcg V hV hbounded htail
  change HalfExponentialGain E (T s) σ (if s then 0 else -δ) c V
  have hbs : EndSlotBounds E (T s) (if s then 0 else -δ) (if s then eta else δ) := hb δ hδ hsmall s
  have hAdj : (T s).adjoint = T s := (end_adjoint_and_compact m hm n hnu hlarge z₀ lambda s).1
  have hi0 := constant_inverse_extra_shift E (T s) hAdj σ (if s then 0 else -δ)
    (if s then eta else δ) hσ hbs 0 (by simpa only [abs_zero] using hbs.1)
  have hi : ConstantEndInverse E (T s) σ (if s then 0 else -δ) (if s then eta else δ) := by
    simpa only [sub_zero,abs_zero] using hi0
  exact half_gain_of_constantInverse E (T s) σ (if s then 0 else -δ) (if s then eta else δ)
    hbs.1 hσ hi c hc.le hcg V hV htail

set_option maxHeartbeats 500000 in
theorem original_rc_normalized_half_cylinders_gain_exponential_graph_weight :
    original_rc_normalized_half_cylinders_gain_exponential_graph_weightExpected := by
  exact actual_halfGainData

run_cmd mark "SECOND_ORIGINAL_END"

section BoundedPerturbation
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem boundedPerturbation_graph (T : E →ₗ.[ℝ] E) (K : E →L[ℝ] E) (x y : E) :
    (x,y) ∈ (K.toLinearMap +ᵥ T).graph ↔ (x,y-K x) ∈ T.graph := by
  let S := K.toLinearMap +ᵥ T
  have hs (u : T.domain) : S u = K (u : E)+T u := by
    rw [LinearPMap.vadd_apply]
    rfl
  rw [LinearPMap.mem_graph_iff,LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨u,hu,hv⟩
    change (u : E) = x at hu
    change S u = y at hv
    refine ⟨u,hu,?_⟩
    have hsum : K x+T u = y := by simpa only [hs,hu] using hv
    calc
      T u = (K x+T u)-K x := by abel
      _ = y-K x := congrArg (·-K x) hsum
  · rintro ⟨u,hu,hv⟩
    change (u : E) = x at hu
    change T u = y-K x at hv
    refine ⟨u,hu,?_⟩
    change S u = y
    rw [hs,hu,hv]
    all_goals module

theorem selfAdjoint_boundedPerturbation (T : E →ₗ.[ℝ] E) (hT : T.adjoint = T)
    (K : E →L[ℝ] E) (hK : ∀ x y : E, inner ℝ (K x) y = inner ℝ x (K y)) :
    (K.toLinearMap +ᵥ T).adjoint = K.toLinearMap +ᵥ T := by
  let S := K.toLinearMap +ᵥ T
  have hTd : Dense (T.domain : Set E) := (LinearPMap.isSelfAdjoint_def.mpr hT).dense_domain
  have hSd : Dense (S.domain : Set E) := by
    change Dense ((K.toLinearMap+ᵥT).domain : Set E)
    rw [LinearPMap.vadd_domain]
    exact hTd
  have hs (u : T.domain) : S u = K (u : E)+T u := by
    rw [LinearPMap.vadd_apply]
    rfl
  have htformal : T.IsFormalAdjoint T := by
    have hh := LinearPMap.adjoint_isFormalAdjoint hTd
    rwa [hT] at hh
  have hsformal : S.IsFormalAdjoint S := by
    intro x y
    rw [hs,hs,inner_add_left,inner_add_right,hK,htformal]
  apply le_antisymm
  · apply LinearPMap.le_of_le_graph
    rintro ⟨x,z⟩ hxz
    obtain ⟨y,hy,hz⟩ := S.adjoint.mem_graph_iff.mp hxz
    change (y : E) = x at hy
    change S.adjoint y = z at hz
    rw [← hy,← hz]
    apply (boundedPerturbation_graph E T K _ _).mpr
    let v : E := S.adjoint y-K (y : E)
    have hcand (a : T.domain) : inner ℝ v (a : E) = inner ℝ (y : E) (T a) := by
      have hh := LinearPMap.adjoint_isFormalAdjoint hSd y a
      rw [hs,inner_add_right] at hh
      dsimp only [v]
      rw [inner_sub_left,hK]
      linarith only [hh]
    have hymem : (y : E) ∈ T.adjoint.domain :=
      LinearPMap.mem_adjoint_domain_of_exists _ ⟨v,hcand⟩
    have happ : T.adjoint ⟨(y : E),hymem⟩ = v :=
      LinearPMap.adjoint_apply_eq hTd _ hcand
    rw [← hT]
    exact T.adjoint.mem_graph_iff.mpr ⟨⟨(y : E),hymem⟩,rfl,happ⟩
  · exact LinearPMap.IsFormalAdjoint.le_adjoint hSd hsformal

end BoundedPerturbation

/- Scalar specialization of the elementary 1D weak primitive argument in the
pinned Task0608KernelResidueAndPrimitive source. Parent objects remain unchanged. -/
namespace ScalarWeakPrimitive
open scoped Convolution
run_cmd mark "SCALAR_WEAK_PRIMITIVE_BEGIN"

private theorem wrA_zeroExtend_integrable
    {a b : ℝ} {H : ℝ → ℝ}
    (hH : IntegrableOn H (Set.Ioo a b) volume) :
    Integrable ((Set.Ioo a b).indicator H) volume := by
  rw [integrable_indicator_iff measurableSet_Ioo]
  exact hH

private theorem wrA_shifted_kernel_deriv
    (rho : ℝ → ℝ) (hRhoC : ContDiff ℝ 1 rho) (x y : ℝ) :
    deriv (fun t => rho (x - t)) y = -(deriv rho (x - y)) := by
  have hRhoD : Differentiable ℝ rho := hRhoC.differentiable one_ne_zero
  have hd : HasDerivAt (fun t => rho (x - t))
      (-(deriv rho (x - y))) y := by
    simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using
      ((hRhoD (x - y)).hasDerivAt.comp y
        ((hasDerivAt_const y x).sub (hasDerivAt_id y)))
  exact hd.deriv

/-- A genuine 1D weak zero derivative annihilates the derivative of the
actual smooth compact convolution whenever its shifted test stays inside
that same interval. The integral and minus-sign dictionary is explicit. -/
private theorem wrA_shifted_kernel_weak_zero
    (a b : ℝ) (hab : a < b)
    (H : ℝ → ℝ)
    (hH : IntegrableOn H (Set.Ioo a b) volume)
    (hWeak : ∀ (phi : ℝ → ℝ) (v : ℝ),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) phi →
      HasCompactSupport phi → tsupport phi ⊆ Set.Ioo a b →
      (∫ y in Set.Ioo a b, inner ℝ (H y) v * deriv phi y) = 0)
    (rho : ℝ → ℝ)
    (hRhoC : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) rho)
    (hRhoS : HasCompactSupport rho) (x : ℝ)
    (hShift : tsupport (fun y => rho (x - y)) ⊆ Set.Ioo a b) :
    (deriv rho ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      ((Set.Ioo a b).indicator H)) x = 0 := by
  let H0 : ℝ → ℝ := (Set.Ioo a b).indicator H
  let phi : ℝ → ℝ := fun y => rho (x - y)
  have hH0 : Integrable H0 volume := wrA_zeroExtend_integrable hH
  have hPhiC : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) phi :=
    hRhoC.comp (contDiff_const.sub contDiff_id)
  have hPhiS : HasCompactSupport phi :=
    hRhoS.comp_homeomorph (Homeomorph.subLeft x)
  have hPhiD (y : ℝ) : deriv phi y = -(deriv rho (x - y)) :=
    wrA_shifted_kernel_deriv rho (hRhoC.of_le (by simp)) x y
  have hScalar (v : ℝ) :
      (∫ y in Set.Ioo a b, inner ℝ (H y) v * deriv rho (x - y)) = 0 := by
    have hw := hWeak phi v hPhiC hPhiS hShift
    have hn : -(∫ y in Set.Ioo a b,
        inner ℝ (H y) v * deriv rho (x - y)) = 0 := by
      simpa only [hPhiD, mul_neg, integral_neg] using hw
    exact neg_eq_zero.mp hn
  have hConv : ConvolutionExistsAt (deriv rho) H0 x
      (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    (hRhoS.deriv.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (hRhoC.continuous_deriv (by simp)) hH0.locallyIntegrable) x
  have hInt : Integrable (fun y => deriv rho (x - y) • H0 y) volume := by
    simpa only [ContinuousLinearMap.lsmul_apply] using hConv.integrable_swap
  change (deriv rho ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H0) x = 0
  rw [convolution_lsmul_swap]
  apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hInt
  intro v
  calc
    (∫ y, inner ℝ v (deriv rho (x - y) • H0 y)) =
        ∫ y, (Set.Ioo a b).indicator
          (fun t => inner ℝ (H t) v * deriv rho (x - t)) y := by
      apply integral_congr_ae
      filter_upwards [] with y
      by_cases hy : y ∈ Set.Ioo a b
      · simp only [H0, Set.indicator_of_mem hy, inner_smul_right]
        rw [real_inner_comm, mul_comm]
      · simp only [H0, Set.indicator_of_notMem hy, smul_zero,
          inner_zero_right]
    _ = (∫ y in Set.Ioo a b, inner ℝ (H y) v * deriv rho (x - y)) :=
      integral_indicator measurableSet_Ioo
    _ = 0 := hScalar v


private theorem wrMollification_hasDerivAt
    (rho : ℝ → ℝ) (H : ℝ → ℝ)
    (hRho : HasCompactSupport rho) (hRhoC : ContDiff ℝ 1 rho)
    (hH : LocallyIntegrable H volume) (x : ℝ) :
    HasDerivAt
      (rho ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H)
      ((deriv rho ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) x) x := by
  exact hRho.hasDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) hRhoC hH x

private theorem primitive_interval_weak_ibp
    {a b : ℝ} (hab : a < b)
    (g : ℝ → ℝ) (hg : IntegrableOn g (Set.Ioo a b) volume)
    (phi : ℝ → ℝ)
    (hphi : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) phi)
    (_hcompact : HasCompactSupport phi)
    (hsupport : tsupport phi ⊆ Set.Ioo a b)
    (v : ℝ) :
    (∫ x in Set.Ioo a b,
      inner ℝ (∫ t in a..x, g t) v * deriv phi x) =
      -(∫ x in Set.Ioo a b, inner ℝ (g x) v * phi x) := by
  let gv : ℝ → ℝ := fun x => inner ℝ v (g x)
  let Pv : ℝ → ℝ := fun x => ∫ t in a..x, gv t
  have hgInt : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hg
  have hgvOn : IntegrableOn gv (Set.Ioo a b) volume := by
    change Integrable (fun x : ℝ => inner ℝ v (g x))
      ((volume : Measure ℝ).restrict (Set.Ioo a b))
    exact Integrable.const_inner v hg.integrable
  have hgvInt : IntervalIntegrable gv volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hgvOn
  have hPvAC : AbsolutelyContinuousOnInterval Pv a b :=
    hgvInt.absolutelyContinuousOnInterval_intervalIntegral
      (c := a) left_mem_uIcc
  have hphiOne : ContDiff ℝ 1 phi := hphi.of_le (by simp)
  have hphiAC : AbsolutelyContinuousOnInterval phi a b :=
    hphiOne.contDiffOn.absolutelyContinuousOnInterval
  have hphiA : phi a = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro ha
    exact (lt_irrefl a) (hsupport ha).1
  have hphiB : phi b = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hb
    exact (lt_irrefl b) (hsupport hb).2
  have hderiv : ∀ᵐ x ∂volume,
      x ∈ Set.uIcc a b → deriv Pv x = gv x := by
    filter_upwards [hgvInt.ae_hasDerivAt_integral] with x hx hxab
    exact (hx hxab a left_mem_uIcc).deriv
  have hderivIntegral :
      (∫ x in a..b, deriv Pv x * phi x) =
        ∫ x in a..b, gv x * phi x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hderiv] with x hx hxab
    rw [hx (uIoc_subset_uIcc hxab)]
  have hibp := hPvAC.integral_mul_deriv_eq_deriv_mul hphiAC
  rw [hphiA, hphiB, mul_zero, mul_zero, sub_self, zero_sub,
    hderivIntegral] at hibp
  have hPv (x : ℝ) (hx : x ∈ Set.Ioo a b) :
      inner ℝ (∫ t in a..x, g t) v = Pv x := by
    have hsub : Set.uIcc a x ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hx.1.le, Set.uIcc_of_le hab.le]
      exact Set.Icc_subset_Icc le_rfl hx.2.le
    have hgax : IntervalIntegrable g volume a x := hgInt.mono_set hsub
    calc
      _ = inner ℝ v (∫ t in a..x, g t) :=
        (real_inner_comm (∫ t in a..x, g t) v).symm
      _ = Pv x := by
        simpa only [Pv, gv, innerSL_apply_apply] using
          ((innerSL ℝ v).intervalIntegral_comp_comm hgax).symm
  have hleft :
      (∫ x in Set.Ioo a b,
        inner ℝ (∫ t in a..x, g t) v * deriv phi x) =
      ∫ x in Set.Ioo a b, Pv x * deriv phi x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [hPv x hx]
  have hright :
      (∫ x in Set.Ioo a b, inner ℝ (g x) v * phi x) =
        ∫ x in Set.Ioo a b, gv x * phi x := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by
      dsimp only [gv]
      rw [real_inner_comm (g x) v])
  simp only [intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo] at hibp
  rw [hleft, hright]
  exact hibp

private theorem wrWeakInterval_inner_ae_constant
    (a b : ℝ) (hab : a < b) (H : ℝ → ℝ)
    (hH : IntegrableOn H (Set.Ioo a b) volume)
    (hWeak : ∀ (phi : ℝ → ℝ) (v : ℝ),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) phi →
      HasCompactSupport phi → tsupport phi ⊆ Set.Ioo a b →
      (∫ y in Set.Ioo a b, inner ℝ (H y) v * deriv phi y) = 0)
    (c d : ℝ) (hac : a < c) (hcd : c < d) (hdb : d < b) :
    ∃ w : ℝ,
      H =ᵐ[volume.restrict (Set.Ioo c d)] (fun _ => w) := by
  classical
  let H0 : ℝ → ℝ := (Set.Ioo a b).indicator H
  have hH0 : Integrable H0 volume := wrA_zeroExtend_integrable hH
  let delta : ℝ := min (c - a) (b - d) / 2
  have hMin : 0 < min (c - a) (b - d) :=
    lt_min (sub_pos.mpr hac) (sub_pos.mpr hdb)
  have hDelta : 0 < delta := half_pos hMin
  have hDeltaL : delta < c - a :=
    lt_of_lt_of_le (half_lt_self hMin) (min_le_left _ _)
  have hDeltaR : delta < b - d :=
    lt_of_lt_of_le (half_lt_self hMin) (min_le_right _ _)
  let epsilon : ℕ → ℝ := fun n => delta / ((n : ℝ) + 1)
  have hEpsPos (n : ℕ) : 0 < epsilon n :=
    div_pos hDelta (by positivity)
  have hEpsLe (n : ℕ) : epsilon n ≤ delta := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [hDelta.le]
  let bump : ℕ → ContDiffBump (0 : ℝ) := fun n =>
    { rIn := epsilon n / 2
      rOut := epsilon n
      rIn_pos := half_pos (hEpsPos n)
      rIn_lt_rOut := half_lt_self (hEpsPos n) }
  let q : ℕ → ℝ → ℝ := fun n =>
    (bump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H0
  have hEpsLim : Tendsto epsilon atTop (𝓝 0) := by
    have hbase := (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)))
    simpa only [epsilon, div_eq_mul_inv, one_mul, mul_zero] using hbase.const_mul delta
  have hBumpLim : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) := hEpsLim
  have hBumpRatio : ∀ᶠ n in atTop, (bump n).rOut ≤ 2 * (bump n).rIn := by
    filter_upwards [] with n
    change epsilon n ≤ 2 * (epsilon n / 2)
    linarith
  have hApprox : ∀ᵐ y ∂volume,
      Tendsto (fun n => q n y) atTop (𝓝 (H0 y)) := by
    exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      hBumpLim hBumpRatio hH0.locallyIntegrable
  have hShift (n : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo c d) :
      tsupport (fun y => (bump n).normed volume (x - y)) ⊆ Set.Ioo a b := by
    have hSupport : Function.support (fun y => (bump n).normed volume (x - y)) ⊆
        Metric.closedBall x (epsilon n) := by
      intro y hy
      have hy' : x - y ∈ Function.support ((bump n).normed volume) := hy
      rw [(bump n).support_normed_eq] at hy'
      have hnorm : ‖x - y‖ < epsilon n := by
        simpa only [dist_zero_right] using Metric.mem_ball.mp hy'
      apply Metric.mem_closedBall.mpr
      calc
        dist y x = ‖y - x‖ := dist_eq_norm _ _
        _ = ‖x - y‖ := norm_sub_rev _ _
        _ ≤ epsilon n := hnorm.le
    have hTSupport : tsupport (fun y => (bump n).normed volume (x - y)) ⊆
        Metric.closedBall x (epsilon n) :=
      closure_minimal hSupport Metric.isClosed_closedBall
    intro y hy
    have hdist : |y - x| ≤ epsilon n := by
      simpa only [Real.dist_eq] using Metric.mem_closedBall.mp (hTSupport hy)
    have hlo := (abs_le.mp hdist).1
    have hhi := (abs_le.mp hdist).2
    constructor <;> linarith [hEpsLe n, hDeltaL, hDeltaR, hx.1, hx.2]
  have hD (n : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo c d) :
      HasDerivAt (q n) 0 x := by
    have hd := (bump n).hasCompactSupport_normed.hasDerivAt_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ)
      (show ContDiff ℝ 1 ((bump n).normed volume) from (bump n).contDiff_normed)
      hH0.locallyIntegrable x
    have hz := wrA_shifted_kernel_weak_zero a b hab H hH hWeak
      ((bump n).normed volume) (bump n).contDiff_normed
      (bump n).hasCompactSupport_normed x (hShift n x hx)
    simpa only [q, H0, hz] using hd
  have hConst (n : ℕ) (x y : ℝ)
      (hx : x ∈ Set.Ioo c d) (hy : y ∈ Set.Ioo c d) : q n x = q n y := by
    apply isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo c d).isPreconnected
      (fun z hz => (hD n z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hD n z hz).deriv) hx hy
  have hSubset : Set.Ioo c d ⊆ Set.Ioo a b := by
    intro y hy
    exact ⟨hac.trans hy.1, hy.2.trans hdb⟩
  have hApproxJ : ∀ᵐ y ∂volume.restrict (Set.Ioo c d),
      Tendsto (fun n => q n y) atTop (𝓝 (H0 y)) :=
    ae_restrict_of_ae hApprox
  have hJPos : 0 < (volume : Measure ℝ) (Set.Ioo c d) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)
  letI : (ae ((volume : Measure ℝ).restrict (Set.Ioo c d))).NeBot :=
    ae_restrict_neBot.mpr (ne_of_gt hJPos)
  obtain ⟨y0, hy0Lim, hy0J⟩ :=
    (hApproxJ.and (ae_restrict_mem measurableSet_Ioo)).exists
  refine ⟨H y0, ?_⟩
  filter_upwards [hApproxJ, ae_restrict_mem measurableSet_Ioo] with y hyLim hyJ
  have hLimY : Tendsto (fun n => q n y) atTop (𝓝 (H y)) := by
    simpa only [H0, Set.indicator_of_mem (hSubset hyJ)] using hyLim
  have hLim0 : Tendsto (fun n => q n y0) atTop (𝓝 (H y0)) := by
    simpa only [H0, Set.indicator_of_mem (hSubset hy0J)] using hy0Lim
  have hSeq : (fun n => q n y) = (fun n => q n y0) :=
    funext (fun n => hConst n y y0 hyJ hy0J)
  have hLim0' : Tendsto (fun n => q n y) atTop (𝓝 (H y0)) := by
    rw [hSeq]
    exact hLim0
  exact tendsto_nhds_unique hLimY hLim0'

/-- The fixed actual one-dimensional weak-zero internal theorem.
No generic interval rigidity is assumed: normalized bump mollifications,
ordinary MVT, AE convolution limits and countable overlap gluing prove it. -/
private theorem wrWeakInterval_zero_ae_constant
    (a b : ℝ) (hab : a < b) (H : ℝ → ℝ)
    (hH : IntegrableOn H (Set.Ioo a b) volume)
    (hWeak : ∀ (phi : ℝ → ℝ) (v : ℝ),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) phi →
      HasCompactSupport phi → tsupport phi ⊆ Set.Ioo a b →
      (∫ y in Set.Ioo a b, inner ℝ (H y) v * deriv phi y) = 0) :
    ∃ w : ℝ,
      H =ᵐ[volume.restrict (Set.Ioo a b)] (fun _ => w) := by
  classical
  let m : ℝ := (a + b) / 2
  let R : ℝ := (b - a) / 2
  have hR : 0 < R := half_pos (sub_pos.mpr hab)
  have hLeft : m - R = a := by dsimp only [m, R]; ring
  have hRight : m + R = b := by dsimp only [m, R]; ring
  have hInner (s : ℝ) (hs : 0 < s) (hsR : s < R) :
      ∃ w : ℝ,
        H =ᵐ[volume.restrict (Set.Ioo (m - s) (m + s))] (fun _ => w) := by
    apply wrWeakInterval_inner_ae_constant a b hab H hH hWeak (m - s) (m + s)
    · linarith [hLeft]
    · linarith
    · linarith [hRight]
  have hHalfPos : 0 < R / 2 := half_pos hR
  have hHalfR : R / 2 < R := half_lt_self hR
  obtain ⟨w, hw⟩ := hInner (R / 2) hHalfPos hHalfR
  have hBasePos : 0 < (volume : Measure ℝ) (Set.Ioo (m - R / 2) (m + R / 2)) := by
    rw [Real.volume_Ioo]
    apply ENNReal.ofReal_pos.mpr
    linarith
  letI : (ae ((volume : Measure ℝ).restrict
      (Set.Ioo (m - R / 2) (m + R / 2)))).NeBot :=
    ae_restrict_neBot.mpr (ne_of_gt hBasePos)
  have hSame (s : ℝ) (hs : 0 < s) (hsR : s < R) (hBase : R / 2 ≤ s) :
      H =ᵐ[volume.restrict (Set.Ioo (m - s) (m + s))] (fun _ => w) := by
    obtain ⟨v, hv⟩ := hInner s hs hsR
    have hSubset : Set.Ioo (m - R / 2) (m + R / 2) ⊆ Set.Ioo (m - s) (m + s) := by
      intro x hx
      constructor <;> linarith [hx.1, hx.2]
    have hvBase : H =ᵐ[volume.restrict (Set.Ioo (m - R / 2) (m + R / 2))]
        (fun _ => v) := ae_restrict_of_ae_restrict_of_subset hSubset hv
    have hConstants : (fun _ : ℝ => w) =ᵐ[
        volume.restrict (Set.Ioo (m - R / 2) (m + R / 2))] (fun _ => v) :=
      hw.symm.trans hvBase
    obtain ⟨x, hx⟩ := hConstants.exists
    exact hv.trans (Filter.Eventually.of_forall (fun _ => hx.symm))
  let Q : Type := {q : ℚ // R / 2 < (q : ℝ) ∧ (q : ℝ) < R}
  let U : Q → Set ℝ := fun q => Set.Ioo (m - (q.1 : ℝ)) (m + (q.1 : ℝ))
  have hCover : Set.Ioo a b = ⋃ q : Q, U q := by
    ext x
    constructor
    · intro hx
      have hxr : |x - m| < R := by
        apply abs_lt.mpr
        constructor <;> linarith [hx.1, hx.2, hLeft, hRight]
      obtain ⟨q, hq, hqR⟩ := exists_rat_btwn
        (max_lt_iff.mpr ⟨hHalfR, hxr⟩ : max (R / 2) |x - m| < R)
      have hqHalf : R / 2 < (q : ℝ) := (le_max_left _ _).trans_lt hq
      have hqx : |x - m| < (q : ℝ) := (le_max_right _ _).trans_lt hq
      refine Set.mem_iUnion.mpr ⟨⟨q, hqHalf, hqR⟩, ?_⟩
      change m - (q : ℝ) < x ∧ x < m + (q : ℝ)
      constructor <;> linarith [(abs_lt.mp hqx).1, (abs_lt.mp hqx).2]
    · intro hx
      obtain ⟨q, hxq⟩ := Set.mem_iUnion.mp hx
      change m - (q.1 : ℝ) < x ∧ x < m + (q.1 : ℝ) at hxq
      constructor <;> linarith [q.property.2, hxq.1, hxq.2, hLeft, hRight]
  refine ⟨w, ?_⟩
  rw [hCover]
  apply (ae_eq_restrict_iUnion_iff U H (fun _ => w)).2
  intro q
  exact hSame (q.1 : ℝ) (hHalfPos.trans q.property.1)
    q.property.2 q.property.1.le


private theorem wrWeakInterval_primitive
    (a b : ℝ) (hab : a < b)
    (F g : ℝ → ℝ)
    (hF : MemLp F 2 (volume.restrict (Set.Ioo a b)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioo a b)))
    (hWeak : ∀ (phi : ℝ → ℝ) (v : ℝ),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) phi →
      HasCompactSupport phi → tsupport phi ⊆ Set.Ioo a b →
      (∫ x in Set.Ioo a b, inner ℝ (F x) v * deriv phi x) =
        -(∫ x in Set.Ioo a b, inner ℝ (g x) v * phi x)) :
    ∃ c : ℝ, F =ᵐ[volume.restrict (Set.Ioo a b)]
      (fun x => c + ∫ t in a..x, g t) := by
  let P : ℝ → ℝ := fun x => ∫ t in a..x, g t
  let H : ℝ → ℝ := fun x => F x - P x
  -- The actual bounded real interval has finite Lebesgue measure.
  -- This is the only finite-measure use in reducing the original L2 inputs to L1.
  have hFOn : IntegrableOn F (Set.Ioo a b) volume :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hF
  have hgOn : IntegrableOn g (Set.Ioo a b) volume :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hg
  have hgInt : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hgOn
  -- The genuine Bochner primitive is continuous on the closed compact interval;
  -- compact continuity supplies its integrability without an extra bound input.
  have hPCont : ContinuousOn P (Set.uIcc a b) := by
    change ContinuousOn (fun x : ℝ => ∫ t in a..x, g t) (Set.uIcc a b)
    exact intervalIntegral.continuousOn_primitive_interval'
      hgInt (a := a) left_mem_uIcc
  have hPInt : IntervalIntegrable P volume a b := hPCont.intervalIntegrable
  have hPOn : IntegrableOn P (Set.Ioo a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1 hPInt
  have hHOn : IntegrableOn H (Set.Ioo a b) volume := hFOn.sub hPOn
  have hWeak0 : ∀ (phi : ℝ → ℝ) (v : ℝ),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) phi →
      HasCompactSupport phi → tsupport phi ⊆ Set.Ioo a b →
      (∫ x in Set.Ioo a b, inner ℝ (H x) v * deriv phi x) = 0 := by
    intro phi v hphi hcompact hsupport
    have hDphi : Continuous (deriv phi) := hphi.continuous_deriv (by simp)
    -- Supply integrability before integral_sub, not merely formal cancellation.
    have hFscalar : IntegrableOn (fun x => inner ℝ (F x) v)
        (Set.Ioo a b) volume := Integrable.inner_const hFOn v
    have hPscalar : IntegrableOn (fun x => inner ℝ (P x) v)
        (Set.Ioo a b) volume := Integrable.inner_const hPOn v
    have hgscalar : IntegrableOn (fun x => inner ℝ (g x) v)
        (Set.Ioo a b) volume := Integrable.inner_const hgOn v
    have hFscalarI : IntervalIntegrable (fun x => inner ℝ (F x) v) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hFscalar
    have hPscalarI : IntervalIntegrable (fun x => inner ℝ (P x) v) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hPscalar
    have hgscalarI : IntervalIntegrable (fun x => inner ℝ (g x) v) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hgscalar
    have hFproductI : IntervalIntegrable
        (fun x => inner ℝ (F x) v * deriv phi x) volume a b :=
      IntervalIntegrable.mul_continuousOn hFscalarI hDphi.continuousOn
    have hPproductI : IntervalIntegrable
        (fun x => inner ℝ (P x) v * deriv phi x) volume a b :=
      IntervalIntegrable.mul_continuousOn hPscalarI hDphi.continuousOn
    have hgproductI : IntervalIntegrable
        (fun x => inner ℝ (g x) v * phi x) volume a b :=
      IntervalIntegrable.mul_continuousOn hgscalarI hphi.continuous.continuousOn
    have hFproduct : IntegrableOn
        (fun x => inner ℝ (F x) v * deriv phi x) (Set.Ioo a b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1 hFproductI
    have hPproduct : IntegrableOn
        (fun x => inner ℝ (P x) v * deriv phi x) (Set.Ioo a b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1 hPproductI
    have hgproduct : IntegrableOn
        (fun x => inner ℝ (g x) v * phi x) (Set.Ioo a b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1 hgproductI
    have hFweak := hWeak phi v hphi hcompact hsupport
    have hPweak :
        (∫ x in Set.Ioo a b, inner ℝ (P x) v * deriv phi x) =
        -(∫ x in Set.Ioo a b, inner ℝ (g x) v * phi x) := by
      simpa only [P] using
        primitive_interval_weak_ibp hab g hgOn phi hphi hcompact hsupport v
    calc
      _ = ∫ x in Set.Ioo a b,
          (inner ℝ (F x) v * deriv phi x - inner ℝ (P x) v * deriv phi x) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by
          simp only [H, inner_sub_left, sub_mul])
      _ = (∫ x in Set.Ioo a b, inner ℝ (F x) v * deriv phi x) -
          (∫ x in Set.Ioo a b, inner ℝ (P x) v * deriv phi x) :=
        integral_sub hFproduct hPproduct
      _ = 0 := by rw [hFweak, hPweak]; exact sub_self _
  -- This is a SAME-source proved internal lemma dependency, not a new premise.
  obtain ⟨c, hc⟩ := wrWeakInterval_zero_ae_constant a b hab H hHOn hWeak0
  refine ⟨c, ?_⟩
  filter_upwards [hc] with x hx
  have hpoint : F x - P x = c := hx
  simpa only [P] using (sub_eq_iff_eq_add.mp hpoint)


run_cmd mark "SCALAR_WEAK_PRIMITIVE_END"
end ScalarWeakPrimitive

section CartanProjection
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def cartanCoefficient (e : E) : E →L[ℝ] ℝ := (‖e‖^2)⁻¹ • innerSL ℝ e
def cartanProjection (e : E) : E →L[ℝ] E := (cartanCoefficient E e).smulRight e

theorem cartanCoefficient_apply (e x : E) : cartanCoefficient E e x = inner ℝ e x / ‖e‖^2 := by
  change (‖e‖^2)⁻¹ * inner ℝ e x = _
  ring

theorem cartanCoefficient_self (e : E) (he : e ≠ 0) : cartanCoefficient E e e = 1 := by
  rw [cartanCoefficient_apply,real_inner_self_eq_norm_sq,div_self]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr he)

theorem cartanProjection_apply (e x : E) : cartanProjection E e x = cartanCoefficient E e x • e := rfl

theorem cartanProjection_idempotent (e : E) (he : e ≠ 0) (x : E) :
    cartanProjection E e (cartanProjection E e x) = cartanProjection E e x := by
  change cartanCoefficient E e ((cartanCoefficient E e x)•e)•e = cartanCoefficient E e x•e
  rw [map_smul,cartanCoefficient_self E e he,smul_eq_mul,mul_one]

theorem cartanProjection_symmetric (e x y : E) :
    inner ℝ (cartanProjection E e x) y = inner ℝ x (cartanProjection E e y) := by
  rw [cartanProjection_apply,cartanProjection_apply,real_inner_smul_left,real_inner_smul_right,
    cartanCoefficient_apply,cartanCoefficient_apply,real_inner_comm x e]
  ring

theorem idempotent_symmetric_norm_bound (P : E →L[ℝ] E)
    (hP : ∀ x, P (P x) = P x)
    (hS : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y)) (x : E) : ‖P x‖ ≤ ‖x‖ := by
  have he : ‖P x‖^2 = inner ℝ (P x) x := by
    rw [← real_inner_self_eq_norm_sq,← hS,hP]
  have hb : ‖P x‖^2 ≤ ‖P x‖*‖x‖ := by
    rw [he]
    exact real_inner_le_norm _ _
  by_cases hz : ‖P x‖ = 0
  · rw [hz]; exact norm_nonneg _
  · have hp : 0 < ‖P x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    apply (mul_le_mul_iff_right₀ hp).mp
    simpa only [pow_two] using hb

theorem idempotent_symmetric_orthogonal (P : E →L[ℝ] E)
    (hP : ∀ x, P (P x) = P x)
    (hS : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y)) (x : E) :
    inner ℝ (P x) (x-P x) = 0 := by
  rw [hS,map_sub,hP,sub_self,inner_zero_right]

theorem idempotent_symmetric_norm_decomposition (P : E →L[ℝ] E)
    (hP : ∀ x, P (P x) = P x)
    (hS : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y)) (x : E) :
    ‖x‖^2 = ‖x-P x‖^2+‖P x‖^2 := by
  calc
    _ = ‖(x-P x)+P x‖^2 := by rw [sub_add_cancel]
    _ = _ := by
      have hz : inner ℝ (x-P x) (P x) = 0 := by
        simpa only [real_inner_comm] using idempotent_symmetric_orthogonal E P hP hS x
      rw [norm_add_sq_real,hz,mul_zero,add_zero]

end CartanProjection

section KernelLift
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem kernelProjection_output_zero (T : E →ₗ.[ℝ] E) (hT : T.adjoint = T)
    (P : E →L[ℝ] E) (hP : ∀ x, P (P x) = P x)
    (hS : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (hk : ∀ x : E, (x,0) ∈ T.graph ↔ P x = x)
    (u v : E) (huv : (u,v) ∈ T.graph) : P v = 0 := by
  have hTd := (LinearPMap.isSelfAdjoint_def.mpr hT).dense_domain
  have hf : T.IsFormalAdjoint T := by
    have hh := LinearPMap.adjoint_isFormalAdjoint hTd
    rwa [hT] at hh
  obtain ⟨a,ha,hTa⟩ := T.mem_graph_iff.mp huv
  obtain ⟨z,hz,hTz⟩ := T.mem_graph_iff.mp ((hk (P v)).mpr (hP v))
  have hh := hf a z
  rw [hTa,hz,hTz,inner_zero_right] at hh
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  calc
    inner ℝ (P v) (P v) = inner ℝ (P (P v)) v := (hS (P v) v).symm
    _ = inner ℝ (P v) v := by rw [hP]
    _ = inner ℝ v (P v) := real_inner_comm _ _
    _ = 0 := hh

theorem kernelLift_coercive (T : E →ₗ.[ℝ] E) (hT : T.adjoint = T)
    (P : E →L[ℝ] E) (hP : ∀ x, P (P x) = P x)
    (hS : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (hk : ∀ x : E, (x,0) ∈ T.graph ↔ P x = x)
    (eta : ℝ) (heta : 0 < eta)
    (hgap : ∀ u : T.domain,
      (∀ v : T.domain, T v = 0 → inner ℝ (u : E) (v : E) = 0) → eta*‖(u : E)‖ ≤ ‖T u‖) :
    let S := (eta•P).toLinearMap +ᵥ T
    ∀ u : S.domain, eta*‖(u : E)‖ ≤ ‖S u‖ := by
  let S := (eta•P).toLinearMap +ᵥ T
  change ∀ u : S.domain, eta*‖(u : E)‖ ≤ ‖S u‖
  intro u
  have hpgraph : (P (u : E),0) ∈ T.graph := (hk _).mpr (hP _)
  have hqgraph : ((u : E)-P (u : E),T u) ∈ T.graph := by
    have hh := T.graph.sub_mem (T.mem_graph u) hpgraph
    simpa only [Prod.mk_sub_mk,sub_zero] using hh
  obtain ⟨q,hq,hTq⟩ := T.mem_graph_iff.mp hqgraph
  change (q : E) = (u : E)-P (u : E) at hq
  change T q = T u at hTq
  have horth (v : T.domain) (hv : T v = 0) : inner ℝ (q : E) (v : E) = 0 := by
    have hvgraph : ((v : E),0) ∈ T.graph := by simpa only [hv] using T.mem_graph v
    have hPv := (hk (v : E)).mp hvgraph
    rw [hq,← hPv,← hS,map_sub,hP,sub_self,inner_zero_left]
  have hqbound := hgap q horth
  rw [hq,hTq] at hqbound
  have hPvT : P (T u) = 0 := kernelProjection_output_zero E T hT P hP hS hk _ _ (T.mem_graph u)
  have hTorth : inner ℝ (P (u : E)) (T u) = 0 := by
    rw [hS,hPvT,inner_zero_right]
  have hSnorm : ‖S u‖^2 = eta^2*‖P (u : E)‖^2+‖T u‖^2 := by
    change ‖((eta•P).toLinearMap+ᵥT) u‖^2 = _
    rw [LinearPMap.vadd_apply]
    change ‖eta•P (u : E)+T u‖^2 = _
    simp only [norm_add_sq_real,real_inner_smul_left,hTorth,mul_zero,add_zero,norm_smul,
      Real.norm_eq_abs,abs_of_pos heta]
    ring
  have hdecomp := idempotent_symmetric_norm_decomposition E P hP hS (u : E)
  have hsq := mul_self_le_mul_self (mul_nonneg heta.le (norm_nonneg ((u : E)-P (u : E)))) hqbound
  have hnormsq : (eta*‖(u : E)‖)^2 ≤ ‖S u‖^2 := by
    nlinarith only [hsq,hSnorm,hdecomp]
  exact (sq_le_sq₀ (mul_nonneg heta.le (norm_nonneg _)) (norm_nonneg _)).mp hnormsq

theorem kernelLift_selfAdjoint (T : E →ₗ.[ℝ] E) (hT : T.adjoint = T)
    (P : E →L[ℝ] E) (hS : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y)) (eta : ℝ) :
    ((eta•P).toLinearMap+ᵥT).adjoint = (eta•P).toLinearMap+ᵥT := by
  apply selfAdjoint_boundedPerturbation E T hT (eta•P)
  intro x y
  change inner ℝ (eta•P x) y = inner ℝ x (eta•P y)
  rw [real_inner_smul_left,real_inner_smul_right,hS]

end KernelLift

section HalfRawWeak
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def HalfRawWeak (u v : ℝ → E) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ Ioi (0 : ℝ) → ∀ b : E,
    (∫ r, deriv ψ r * inner ℝ b (u r) ∂HalfMeasure) =
      -(∫ r, ψ r * inner ℝ b (v r) ∂HalfMeasure)

theorem half_raw_weak_product (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (u du : HalfL2 E) (v dv : ℝ → E) (hu : HalfWeak E u du)
    (hv : (fun r => v r) =ᵐ[HalfMeasure] fun r => χ r • u r)
    (hdv : (fun r => dv r) =ᵐ[HalfMeasure] fun r => χ r • du r + deriv χ r • u r) :
    HalfRawWeak E v dv := by
  intro φ hφ hc hs x
  let g : ℝ → ℝ := fun r => χ r * φ r
  have hg : ContDiff ℝ ∞ g := hχ.mul hφ
  have hgc : HasCompactSupport g := hc.mul_left
  have hgs : tsupport g ⊆ Ioi (0 : ℝ) :=
    (tsupport_mul_subset_right (f := χ) (g := φ)).trans hs
  have hweak := hu g hg hgc hgs x
  have hd (r : ℝ) : deriv g r = deriv χ r * φ r + χ r * deriv φ r :=
    ((hχ.differentiable (by simp) r).hasDerivAt.mul
      (hφ.differentiable (by simp) r).hasDerivAt).deriv
  have hi1 : Integrable (fun r => (deriv χ r * φ r) * inner ℝ x (u r)) HalfMeasure :=
    half_compact_pairing_integrable E u _
      ((hχ.continuous_deriv (by simp)).mul hφ.continuous) hc.mul_left x
  have hi2 : Integrable (fun r => (χ r * deriv φ r) * inner ℝ x (u r)) HalfMeasure :=
    half_compact_pairing_integrable E u _
      (hχ.continuous.mul (hφ.continuous_deriv (by simp))) hc.deriv.mul_left x
  have heq : (fun r => deriv g r * inner ℝ x (u r)) =
      (fun r => (deriv χ r * φ r) * inner ℝ x (u r)) +
      (fun r => (χ r * deriv φ r) * inner ℝ x (u r)) := by
    funext r
    rw [hd,add_mul]
    rfl
  rw [heq] at hweak
  change (∫ r, (deriv χ r * φ r) * inner ℝ x (u r) +
    (χ r * deriv φ r) * inner ℝ x (u r) ∂HalfMeasure) = _ at hweak
  rw [integral_add hi1 hi2] at hweak
  have h1 : (∫ r, deriv φ r * inner ℝ x (v r) ∂HalfMeasure) =
      ∫ r, (χ r * deriv φ r) * inner ℝ x (u r) ∂HalfMeasure := by
    apply integral_congr_ae
    filter_upwards [hv] with r hr
    rw [hr,real_inner_smul_right]
    ring
  have h2 : (∫ r, φ r * inner ℝ x (dv r) ∂HalfMeasure) =
      (∫ r, g r * inner ℝ x (du r) ∂HalfMeasure) +
      ∫ r, (deriv χ r * φ r) * inner ℝ x (u r) ∂HalfMeasure := by
    have hicu := half_compact_pairing_integrable E du g hg.continuous hgc x
    rw [← integral_add hicu hi1]
    apply integral_congr_ae
    filter_upwards [hdv] with r hr
    rw [hr,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    dsimp only [g,Pi.add_apply]
    ring
  rw [h1,h2]
  linarith only [hweak]


end HalfRawWeak

namespace ScalarWeakPrimitive

theorem half_interval_restrict (a b : ℝ) (ha : 0 < a) (f : ℝ → ℝ)
    (hf : ∀ r, r ∉ Ioo a b → f r = 0) :
    (∫ r, f r ∂HalfMeasure) = ∫ r in Ioo a b, f r := by
  change (∫ r in Ioi (0 : ℝ), f r) = _
  rw [← integral_indicator isOpen_Ioi.measurableSet,← integral_indicator isOpen_Ioo.measurableSet]
  apply integral_congr_ae
  exact Eventually.of_forall fun r => by
    by_cases hr : r ∈ Ioo a b
    · rw [Set.indicator_of_mem hr,Set.indicator_of_mem (show r ∈ Ioi (0 : ℝ) from ha.trans hr.1)]
    · rw [Set.indicator_of_notMem hr]
      by_cases hp : r ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hp,hf r hr]
      · rw [Set.indicator_of_notMem hp]

theorem half_raw_scalar_primitive (F g : ℝ → ℝ) (hg : Integrable g volume)
    (hF : ∀ a b : ℝ, 0 < a → a < b → MemLp F 2 (volume.restrict (Ioo a b)))
    (hg2 : ∀ a b : ℝ, 0 < a → a < b → MemLp g 2 (volume.restrict (Ioo a b)))
    (hw : HalfRawWeak ℝ F g) :
    ∃ C : ℝ, (F =ᵐ[HalfMeasure] fun r => C+∫ t in (1 : ℝ)..r, g t) ∧
      Continuous (fun r => C+∫ t in (1 : ℝ)..r, g t) := by
  classical
  let a : ℕ → ℝ := fun n => 1/((n : ℝ)+2)
  let b : ℕ → ℝ := fun n => (n : ℝ)+2
  have ha (n : ℕ) : 0 < a n := by dsimp only [a]; positivity
  have ha1 (n : ℕ) : a n < 1 := by
    change (1 : ℝ)/((n : ℝ)+2) < 1
    apply (div_lt_one (by positivity : 0 < (n : ℝ)+2)).mpr
    linarith only [(show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
  have hb1 (n : ℕ) : 1 < b n := by dsimp only [b]; linarith only [(show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
  have hab (n : ℕ) : a n < b n := (ha1 n).trans (hb1 n)
  have hex (n : ℕ) : ∃ C : ℝ, F =ᵐ[volume.restrict (Ioo (a n) (b n))]
      fun r => C+∫ t in a n..r, g t := by
    apply wrWeakInterval_primitive (a n) (b n) (hab n) F g
      (hF (a n) (b n) (ha n) (hab n)) (hg2 (a n) (b n) (ha n) (hab n))
    intro φ v hφ hc hs
    have hweak := hw φ hφ hc (hs.trans (fun r hr => (ha n).trans hr.1)) v
    have hl := half_interval_restrict (a n) (b n) (ha n)
      (fun r => deriv φ r * inner ℝ v (F r)) (by
        intro r hr
        have hz : deriv φ r = 0 := image_eq_zero_of_notMem_tsupport fun h => hr (hs (tsupport_deriv_subset h))
        rw [hz,zero_mul])
    have hr := half_interval_restrict (a n) (b n) (ha n)
      (fun r => φ r * inner ℝ v (g r)) (by
        intro r hr
        have hz : φ r = 0 := image_eq_zero_of_notMem_tsupport fun h => hr (hs h)
        rw [hz,zero_mul])
    rw [hl,hr] at hweak
    simpa only [real_inner_comm,mul_comm] using hweak
  choose C hC using hex
  let B : ℕ → ℝ := fun n => C n+∫ t in a n..(1 : ℝ), g t
  let H : ℝ → ℝ := fun r => F r-∫ t in (1 : ℝ)..r, g t
  have hprim (n : ℕ) (r : ℝ) : (∫ t in a n..r, g t) =
      (∫ t in a n..(1 : ℝ), g t)+(∫ t in (1 : ℝ)..r, g t) :=
    (intervalIntegral.integral_add_adjacent_intervals hg.intervalIntegrable hg.intervalIntegrable).symm
  have hlocal (n : ℕ) : H =ᵐ[volume.restrict (Ioo (a n) (b n))] fun _ => B n := by
    filter_upwards [hC n] with r hr
    dsimp only [H,B]
    rw [hr,hprim]
    ring
  have hbase (n : ℕ) : Ioo (a 0) (b 0) ⊆ Ioo (a n) (b n) := by
    have han : a n ≤ a 0 := by
      dsimp only [a]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      simp only [Nat.cast_zero,zero_add,one_mul]
      linarith only [(show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
    have hbn : b 0 ≤ b n := by dsimp only [b]; norm_num
    intro r hr
    exact ⟨han.trans_lt hr.1,hr.2.trans_le hbn⟩
  have hpos : 0 < (volume : Measure ℝ) (Ioo (a 0) (b 0)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab 0))
  letI : NeBot (ae ((volume : Measure ℝ).restrict (Ioo (a 0) (b 0)))) :=
    ae_restrict_neBot.mpr (ne_of_gt hpos)
  have hsame (n : ℕ) : B n = B 0 := by
    have hn := ae_restrict_of_ae_restrict_of_subset (hbase n) (hlocal n)
    obtain ⟨r,hr⟩ := ((hlocal 0).symm.trans hn).exists
    exact hr.symm
  have hcover : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (a n) (b n) := by
    ext r
    constructor
    · intro hr
      change 0 < r at hr
      obtain ⟨n,hn⟩ := exists_nat_gt (max r r⁻¹)
      refine Set.mem_iUnion.mpr ⟨n,?_,?_⟩
      · change 1/((n : ℝ)+2) < r
        apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ)+2)).mpr
        have hi : r⁻¹ < (n : ℝ)+2 := by have hh := (le_max_right r r⁻¹).trans_lt hn; linarith
        simpa only [mul_inv_cancel₀ (ne_of_gt hr)] using mul_lt_mul_of_pos_left hi hr
      · change r < (n : ℝ)+2
        have hh := (le_max_left r r⁻¹).trans_lt hn
        linarith
    · intro hr
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hr
      exact (ha n).trans hn.1
  have hglobal : H =ᵐ[HalfMeasure] fun _ => B 0 := by
    change H =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun _ => B 0
    rw [hcover]
    apply (ae_eq_restrict_iUnion_iff (fun n : ℕ => Ioo (a n) (b n)) H (fun _ => B 0)).mpr
    intro n
    exact (hlocal n).trans (Eventually.of_forall fun _ => hsame n)
  refine ⟨B 0,?_,?_⟩
  · filter_upwards [hglobal] with r hr
    exact sub_eq_iff_eq_add.mp hr
  · exact continuous_const.add (intervalIntegral.continuous_primitive (fun _ _ => hg.intervalIntegrable) 1)

end ScalarWeakPrimitive

section HalfProjection
variable (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem halfWeak_map (Q : E →L[ℝ] F) (u v : HalfL2 E) (hu : HalfWeak E u v) :
    HalfWeak F ((Q.compLpL 2 HalfMeasure) u) ((Q.compLpL 2 HalfMeasure) v) := by
  intro φ hφ hc hs x
  have hl : (∫ r, deriv φ r * inner ℝ x (((Q.compLpL 2 HalfMeasure) u) r) ∂HalfMeasure) =
      ∫ r, deriv φ r * inner ℝ (Q.adjoint x) (u r) ∂HalfMeasure := by
    apply integral_congr_ae
    filter_upwards [Q.coeFn_compLpL u] with r hr
    rw [hr,← Q.adjoint_inner_left]
  have hr : (∫ r, φ r * inner ℝ x (((Q.compLpL 2 HalfMeasure) v) r) ∂HalfMeasure) =
      ∫ r, φ r * inner ℝ (Q.adjoint x) (v r) ∂HalfMeasure := by
    apply integral_congr_ae
    filter_upwards [Q.coeFn_compLpL v] with r hr
    rw [hr,← Q.adjoint_inner_left]
  rw [hl,hr]
  exact hu φ hφ hc hs (Q.adjoint x)

end HalfProjection

section ComplementGraph
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem kernelProjection_complement_graph (T : E →ₗ.[ℝ] E) (hT : T.adjoint = T)
    (P : E →L[ℝ] E) (hP : ∀ x, P (P x) = P x)
    (hS : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (hk : ∀ x : E, (x,0) ∈ T.graph ↔ P x = x)
    (eta : ℝ) (u v : E) (huv : (u,v) ∈ T.graph) :
    (u-P u,v-P v) ∈ ((eta•P).toLinearMap+ᵥT).graph := by
  have hpgraph : (P u,0) ∈ T.graph := (hk _).mpr (hP _)
  have hPv : P v = 0 := kernelProjection_output_zero E T hT P hP hS hk u v huv
  have hPu : P (u-P u) = 0 := by rw [map_sub,hP,sub_self]
  apply (boundedPerturbation_graph E T (eta•P) _ _).mpr
  change (u-P u,(v-P v)-eta•P (u-P u)) ∈ T.graph
  rw [hPv,hPu,smul_zero,sub_zero,sub_zero]
  have hh := T.graph.sub_mem huv hpgraph
  simpa only [Prod.mk_sub_mk,sub_zero] using hh

theorem exponentially_small_forcing (Q : E →L[ℝ] E) (a ρ M : ℝ) (haρ : a ≤ ρ) (hM : 0 ≤ M)
    (V : ℝ → E →L[ℝ] E) (hV : AEStronglyMeasurable V HalfMeasure)
    (hb : ∀ᵐ r : ℝ ∂HalfMeasure, ‖V r‖ ≤ M*Real.exp (-ρ*r)) (u : HalfL2 E) :
    ∃ f : HalfL2 E, (fun r => f r) =ᵐ[HalfMeasure]
      fun r => Real.exp (a*r) • Q (V r (u r)) := by
  let raw : ℝ → E := fun r => Real.exp (a*r) • Q (V r (u r))
  have hEval : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have hm : AEStronglyMeasurable raw HalfMeasure :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.smul
      (Q.continuous.comp_aestronglyMeasurable (hEval.comp_aestronglyMeasurable (hV.prodMk (Lp.aestronglyMeasurable u))))
  have hn : ∀ᵐ r : ℝ ∂HalfMeasure, ‖raw r‖ ≤ (‖Q‖*M)*‖u r‖ := by
    filter_upwards [hb,ae_restrict_mem isOpen_Ioi.measurableSet] with r hVr hr
    have hp : Real.exp ((a-ρ)*r) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr haρ) hr.le)
    have he : Real.exp (a*r)*Real.exp (-ρ*r) = Real.exp ((a-ρ)*r) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hq := Q.le_opNorm (V r (u r))
    have hv := (V r).le_opNorm (u r)
    have hv' := mul_le_mul_of_nonneg_right hVr (norm_nonneg (u r))
    have hq' : ‖Q (V r (u r))‖ ≤ ‖Q‖*(M*Real.exp (-ρ*r)*‖u r‖) :=
      hq.trans (mul_le_mul_of_nonneg_left (hv.trans hv') Q.opNorm_nonneg)
    dsimp only [raw]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (a*r)*(‖Q‖*(M*Real.exp (-ρ*r)*‖u r‖)) :=
        mul_le_mul_of_nonneg_left hq' (Real.exp_pos _).le
      _ = (‖Q‖*M*‖u r‖)*(Real.exp (a*r)*Real.exp (-ρ*r)) := by ring
      _ = (‖Q‖*M*‖u r‖)*Real.exp ((a-ρ)*r) := by rw [he]
      _ ≤ (‖Q‖*M*‖u r‖)*1 := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  obtain ⟨f,hf,hnf⟩ := lp_of_ae_norm_bound E HalfMeasure raw hm u (‖Q‖*M) hn
  exact ⟨f,hf⟩

end ComplementGraph

section ProjectedPhysicalGain
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem projected_physical_gain (T : E →ₗ.[ℝ] E) (hT : T.adjoint = T)
    (P : E →L[ℝ] E) (hP : ∀ x, P (P x) = P x)
    (hS : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (hk : ∀ x : E, (x,0) ∈ T.graph ↔ P x = x)
    (eta : ℝ) (heta : 0 < eta)
    (hgap : ∀ u : T.domain,
      (∀ v : T.domain, T v = 0 → inner ℝ (u : E) (v : E) = 0) → eta*‖(u : E)‖ ≤ ‖T u‖)
    (d σ ρ M : ℝ) (hd : 0 ≤ d) (hdeta : d < eta/4) (hσ : σ = 1 ∨ σ = -1)
    (hdρ : d < ρ) (hM : 0 ≤ M) (V : ℝ → E →L[ℝ] E)
    (hV : AEStronglyMeasurable V HalfMeasure)
    (hVb : ∀ᵐ r : ℝ ∂HalfMeasure, ‖V r‖ ≤ M*Real.exp (-ρ*r))
    (u ut uw : HalfL2 E) (hu : HalfWeak E u ut)
    (hg : ∀ᵐ r : ℝ ∂HalfMeasure, (u r,uw r) ∈ T.graph)
    (he : ∀ᵐ r : ℝ ∂HalfMeasure, σ•ut r+uw r+(σ*d)•u r+V r (u r) = 0)
    (c : ℝ) (hc : 0 < c) (hceta : c < eta/2) (hcρ : c < ρ-d) :
    ∃ v vt vw : HalfL2 E, HalfWeak E v vt ∧
      (∀ᵐ r : ℝ ∂HalfMeasure, (v r,vw r) ∈ T.graph) ∧
      (∀ᵐ r : ℝ ∂HalfMeasure,
        v r = Real.exp ((d+c)*r)•(u r-P (u r)) ∧
        vt r = Real.exp ((d+c)*r)•((ut r-P (ut r))+(d+c)•(u r-P (u r))) ∧
        vw r = Real.exp ((d+c)*r)•uw r) := by
  let Q : E →L[ℝ] E := ContinuousLinearMap.id ℝ E-P
  let S : E →ₗ.[ℝ] E := (eta•P).toLinearMap+ᵥT
  let b := σ*d
  let a := d+c
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hbabs : |b| = d := by dsimp only [b]; rw [abs_mul,hσabs,abs_of_nonneg hd,one_mul]
  have hgapp : 0 < eta-d := by linarith only [hdeta,heta]
  have hSA : S.adjoint = S := kernelLift_selfAdjoint E T hT P hS eta
  have hScoercive := kernelLift_coercive E T hT P hP hS hk eta heta hgap
  have hSb (w : S.domain) : (eta-d)*‖(w : E)‖ ≤ ‖S w+b•(w : E)‖ := by
    have ht := norm_sub_le (S w+b•(w : E)) (b•(w : E))
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,hbabs] at ht
    nlinarith only [hScoercive w,ht]
  have hinv : ConstantEndInverse E S σ b (eta-d) :=
    source_constant_end_inverse E S hSA σ b (eta-d) hσ hgapp hSb
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hag : a < eta-d := by dsimp only [a]; linarith only [hdeta,hceta]
  have haρ : a ≤ ρ := by dsimp only [a]; linarith only [hcρ]
  have hρ : 0 ≤ ρ := (hd.trans_lt hdρ).le
  obtain ⟨f,hf⟩ := exponentially_small_forcing E (-Q) 0 ρ M hρ hM V hV hVb u
  obtain ⟨fw,hfw⟩ := exponentially_small_forcing E (-Q) a ρ M haρ hM V hV hVb u
  have hf' : (fun r => f r) =ᵐ[HalfMeasure] fun r => (-Q) (V r (u r)) := by
    simpa only [zero_mul,Real.exp_zero,one_smul] using hf
  let u0 := (Q.compLpL 2 HalfMeasure) u
  let ut0 := (Q.compLpL 2 HalfMeasure) ut
  let uw0 := (Q.compLpL 2 HalfMeasure) uw
  have hu0 : HalfWeak E u0 ut0 := halfWeak_map E E Q u ut hu
  have hg0 : ∀ᵐ r : ℝ ∂HalfMeasure, (u0 r,uw0 r) ∈ S.graph := by
    filter_upwards [hg,Q.coeFn_compLpL u,Q.coeFn_compLpL uw] with r hr hur hwr
    change (((Q.compLpL 2 HalfMeasure) u) r,((Q.compLpL 2 HalfMeasure) uw) r) ∈ _
    rw [hur,hwr]
    exact kernelProjection_complement_graph E T hT P hP hS hk eta _ _ hr
  have he0 : ∀ᵐ r : ℝ ∂HalfMeasure,
      σ•ut0 r+uw0 r+b•u0 r+(0 : E →L[ℝ] E) (u0 r) = f r := by
    filter_upwards [he,hf',Q.coeFn_compLpL u,Q.coeFn_compLpL ut,Q.coeFn_compLpL uw]
      with r her hfr hur htr hwr
    change σ•((Q.compLpL 2 HalfMeasure) ut) r+((Q.compLpL 2 HalfMeasure) uw) r+
      b•((Q.compLpL 2 HalfMeasure) u) r+(0 : E →L[ℝ] E) (((Q.compLpL 2 HalfMeasure) u) r) = _
    rw [hur,htr,hwr,hfr]
    have hh := congrArg Q her
    rw [map_add,map_add,map_add,map_smul,map_smul,map_zero] at hh
    simpa only [ContinuousLinearMap.zero_apply,add_zero,ContinuousLinearMap.neg_apply] using
      eq_neg_of_add_eq_zero_left hh
  have hfw0 : ∀ᵐ r : ℝ ∂HalfMeasure, fw r = Real.exp (a*r)•f r := by
    filter_upwards [hf',hfw] with r hfr hfwr
    rw [hfr,hfwr]
  have htail0 : ∀ ε : ℝ, 0 < ε → ∃ R > (0 : ℝ),
      ∀ᵐ r : ℝ ∂HalfMeasure, R ≤ r → ‖(0 : ℝ → E →L[ℝ] E) r‖ ≤ ε := by
    intro ε hε
    refine ⟨1,zero_lt_one,Eventually.of_forall fun r hr => ?_⟩
    simpa only [Pi.zero_apply,norm_zero] using hε.le
  obtain ⟨C,hC,hgain⟩ := half_gain_of_constantInverse E S σ b (eta-d) hgapp hσ hinv a ha hag
    (0 : ℝ → E →L[ℝ] E) aestronglyMeasurable_const htail0
  obtain ⟨v,vt,vw,hv,hvg,hraw,hn⟩ := hgain u0 ut0 uw0 f fw hu0 hg0 he0 hfw0
  have hpv : ∀ᵐ r : ℝ ∂HalfMeasure, P (v r) = 0 := by
    filter_upwards [hraw,Q.coeFn_compLpL u] with r hr hur
    rw [hr.1,hur,map_smul]
    change Real.exp (a*r)•P (u r-P (u r)) = 0
    rw [map_sub,hP,sub_self,smul_zero]
  have hvgT : ∀ᵐ r : ℝ ∂HalfMeasure, (v r,vw r) ∈ T.graph := by
    filter_upwards [hvg,hpv] with r hr hp
    have hh := (boundedPerturbation_graph E T (eta•P) (v r) (vw r)).mp hr
    change (v r,vw r-eta•P (v r)) ∈ T.graph at hh
    simpa only [hp,smul_zero,sub_zero] using hh
  refine ⟨v,vt,vw,hv,hvgT,?_⟩
  filter_upwards [hraw,Q.coeFn_compLpL u,Q.coeFn_compLpL ut,Q.coeFn_compLpL uw,hg]
    with r hr hur htr hwr hgr
  rw [hur,htr,hwr] at hr
  have hpw := kernelProjection_output_zero E T hT P hP hS hk _ _ hgr
  simpa only [Q,ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,hpw,sub_zero] using hr

end ProjectedPhysicalGain

section CrossLp
variable (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem lp_of_cross_norm_bound (μ : Measure ℝ) (f : ℝ → F)
    (hf : AEStronglyMeasurable f μ) (u : Lp E 2 μ) (B : ℝ)
    (hb : ∀ᵐ r : ℝ ∂μ, ‖f r‖ ≤ B*‖u r‖) :
    ∃ v : Lp F 2 μ, (fun r => v r) =ᵐ[μ] f ∧ ‖v‖ ≤ B*‖u‖ := by
  have hm : MemLp f 2 μ := (Lp.memLp u).of_le_mul hf hb
  let v := hm.toLp f
  have hv : (fun r => v r) =ᵐ[μ] f := hm.coeFn_toLp
  refine ⟨v,hv,?_⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hv,hb] with r hr hbr
  rw [hr]
  exact hbr

theorem exponentially_small_forcing_to (Q : E →L[ℝ] F) (a ρ M : ℝ) (haρ : a ≤ ρ) (hM : 0 ≤ M)
    (V : ℝ → E →L[ℝ] E) (hV : AEStronglyMeasurable V HalfMeasure)
    (hb : ∀ᵐ r : ℝ ∂HalfMeasure, ‖V r‖ ≤ M*Real.exp (-ρ*r)) (u : HalfL2 E) :
    ∃ f : HalfL2 F, (fun r => f r) =ᵐ[HalfMeasure]
      fun r => Real.exp (a*r) • Q (V r (u r)) := by
  let raw : ℝ → F := fun r => Real.exp (a*r) • Q (V r (u r))
  have hEval : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have hm : AEStronglyMeasurable raw HalfMeasure :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.smul
      (Q.continuous.comp_aestronglyMeasurable (hEval.comp_aestronglyMeasurable (hV.prodMk (Lp.aestronglyMeasurable u))))
  have hn : ∀ᵐ r : ℝ ∂HalfMeasure, ‖raw r‖ ≤ (‖Q‖*M)*‖u r‖ := by
    filter_upwards [hb,ae_restrict_mem isOpen_Ioi.measurableSet] with r hVr hr
    have hp : Real.exp ((a-ρ)*r) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr haρ) hr.le)
    have he : Real.exp (a*r)*Real.exp (-ρ*r) = Real.exp ((a-ρ)*r) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hq := Q.le_opNorm (V r (u r))
    have hv := (V r).le_opNorm (u r)
    have hv' := mul_le_mul_of_nonneg_right hVr (norm_nonneg (u r))
    have hq' : ‖Q (V r (u r))‖ ≤ ‖Q‖*(M*Real.exp (-ρ*r)*‖u r‖) :=
      hq.trans (mul_le_mul_of_nonneg_left (hv.trans hv') Q.opNorm_nonneg)
    dsimp only [raw]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (a*r)*(‖Q‖*(M*Real.exp (-ρ*r)*‖u r‖)) :=
        mul_le_mul_of_nonneg_left hq' (Real.exp_pos _).le
      _ = (‖Q‖*M*‖u r‖)*(Real.exp (a*r)*Real.exp (-ρ*r)) := by ring
      _ = (‖Q‖*M*‖u r‖)*Real.exp ((a-ρ)*r) := by rw [he]
      _ ≤ (‖Q‖*M*‖u r‖)*1 := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  obtain ⟨f,hf,hnf⟩ := lp_of_cross_norm_bound E F HalfMeasure raw hm u (‖Q‖*M) hn
  exact ⟨f,hf⟩


end CrossLp

namespace ScalarExponentialTail

theorem exp_neg_half_memLp (κ : ℝ) (hκ : 0 < κ) :
    MemLp (fun r : ℝ => Real.exp (-κ*r)) 2 HalfMeasure := by
  have hm : AEStronglyMeasurable (fun r : ℝ => Real.exp (-κ*r)) HalfMeasure :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).mpr
  have hi := integrableOn_exp_mul_Ioi (a := -2*κ) (by linarith only [hκ]) 0
  have he (r : ℝ) : Real.exp (-κ*r)^2 = Real.exp ((-2*κ)*r) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  simpa only [he,HalfMeasure,IntegrableOn] using hi

theorem weighted_half_integrable (κ : ℝ) (hκ : 0 < κ) (g G : HalfL2 ℝ)
    (hG : ∀ᵐ r : ℝ ∂HalfMeasure, G r = Real.exp (κ*r)*g r) :
    Integrable ((Ioi (0 : ℝ)).indicator (fun r => g r)) volume := by
  have hm : MemLp (fun r : ℝ => Real.exp (-κ*r)*G r) 1 HalfMeasure :=
    (exp_neg_half_memLp κ hκ).fun_mul (Lp.memLp G)
  have hi : Integrable (fun r : ℝ => Real.exp (-κ*r)*G r) HalfMeasure :=
    memLp_one_iff_integrable.mp hm
  have hg : Integrable (fun r : ℝ => g r) HalfMeasure := hi.congr (by
    filter_upwards [hG] with r hr
    rw [hr]
    have he : Real.exp (-κ*r)*Real.exp (κ*r) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 1 <;> ring
    rw [← mul_assoc,he,one_mul])
  exact (integrable_indicator_iff isOpen_Ioi.measurableSet).mpr hg

theorem tail_kernel_norm (κ : ℝ) (hκ : 0 < κ) (r : ℝ) (hr : 0 < r) :
    ∃ W : HalfL2 ℝ,
      ((fun t => W t) =ᵐ[HalfMeasure] (Ioi r).indicator (fun t => Real.exp (-κ*t))) ∧
      ‖W‖ ≤ (1+(2*κ)⁻¹)*Real.exp (-κ*r) := by
  let w : ℝ → ℝ := (Ioi r).indicator (fun t => Real.exp (-κ*t))
  have hw : MemLp w 2 HalfMeasure := (exp_neg_half_memLp κ hκ).indicator isOpen_Ioi.measurableSet
  let W : HalfL2 ℝ := hw.toLp w
  have hW : (fun t => W t) =ᵐ[HalfMeasure] w := hw.coeFn_toLp
  have he (t : ℝ) : Real.exp (-κ*t)^2 = Real.exp ((-2*κ)*t) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hnorm : ‖W‖^2 = (2*κ)⁻¹*Real.exp (-κ*r)^2 := by
    calc
      _ = ∫ t, W t^2 ∂HalfMeasure := by
        simpa only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs] using L2.inner_def (𝕜 := ℝ) W W
      _ = ∫ t, (Ioi r).indicator (fun t => Real.exp ((-2*κ)*t)) t ∂HalfMeasure := by
        apply integral_congr_ae
        filter_upwards [hW] with t ht
        rw [ht]
        dsimp only [w]
        by_cases hp : t ∈ Ioi r
        · rw [Set.indicator_of_mem hp,Set.indicator_of_mem hp,he]
        · rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem hp,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
      _ = ∫ t in Ioi r, Real.exp ((-2*κ)*t) ∂HalfMeasure := integral_indicator isOpen_Ioi.measurableSet
      _ = ∫ t in Ioi r, Real.exp ((-2*κ)*t) := by
        rw [show HalfMeasure = volume.restrict (Ioi (0 : ℝ)) from rfl,
          Measure.restrict_restrict isOpen_Ioi.measurableSet,
          inter_eq_left.mpr (Ioi_subset_Ioi hr.le)]
      _ = -Real.exp ((-2*κ)*r)/(-2*κ) := integral_exp_mul_Ioi (by linarith only [hκ]) r
      _ = _ := by rw [← he]; field_simp <;> ring
  let k := (2*κ)⁻¹
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hle : k ≤ (1+k)^2 := by nlinarith only [hk,sq_nonneg k]
  have hm := mul_le_mul_of_nonneg_right hle (sq_nonneg (Real.exp (-κ*r)))
  have hs : ‖W‖^2 ≤ ((1+k)*Real.exp (-κ*r))^2 := by
    rw [hnorm]
    change k*Real.exp (-κ*r)^2 ≤ _
    nlinarith only [hm]
  exact ⟨W,hW,(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hs⟩

theorem weighted_tail_bound (κ : ℝ) (hκ : 0 < κ) (g G : HalfL2 ℝ)
    (hG : ∀ᵐ r : ℝ ∂HalfMeasure, G r = Real.exp (κ*r)*g r)
    (r : ℝ) (hr : 0 < r) :
    |∫ t in Ioi r, (Ioi (0 : ℝ)).indicator (fun t => g t) t| ≤
      ((1+(2*κ)⁻¹)*‖G‖)*Real.exp (-κ*r) := by
  obtain ⟨W,hW,hnW⟩ := tail_kernel_norm κ hκ r hr
  have hi : inner ℝ W G = ∫ t in Ioi r, (Ioi (0 : ℝ)).indicator (fun t => g t) t := by
    rw [L2.inner_def]
    have heq : (fun t => inner ℝ (W t) (G t)) =ᵐ[HalfMeasure] (Ioi r).indicator (fun t => g t) := by
      filter_upwards [hW,hG] with t hwt hgt
      rw [Real.inner_apply,hwt]
      by_cases hp : t ∈ Ioi r
      · rw [Set.indicator_of_mem hp,Set.indicator_of_mem hp,hgt]
        have he : Real.exp (-κ*t)*Real.exp (κ*t) = 1 := by
          rw [← Real.exp_add]
          convert Real.exp_zero using 1 <;> ring
        rw [← mul_assoc,he,one_mul]
      · rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem hp,zero_mul]
    rw [integral_congr_ae heq,integral_indicator isOpen_Ioi.measurableSet]
    let gf : ℝ → ℝ := fun t => g t
    change (∫ t in Ioi r, gf t ∂HalfMeasure) = ∫ t in Ioi r, (Ioi (0 : ℝ)).indicator gf t
    clear_value gf
    rw [show HalfMeasure = volume.restrict (Ioi (0 : ℝ)) from rfl,
      Measure.restrict_restrict isOpen_Ioi.measurableSet,
      inter_eq_left.mpr (Ioi_subset_Ioi hr.le)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem isOpen_Ioi.measurableSet] with t ht
    rw [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from hr.trans ht)]
  have hh := norm_inner_le_norm (𝕜 := ℝ) W G
  rw [hi,Real.norm_eq_abs] at hh
  have hn := mul_le_mul_of_nonneg_right hnW (norm_nonneg G)
  calc
    _ ≤ ‖W‖*‖G‖ := hh
    _ ≤ ((1+(2*κ)⁻¹)*Real.exp (-κ*r))*‖G‖ := hn
    _ = _ := by ring

end ScalarExponentialTail

section CartanScalarRaw
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem cartanCoefficient_graph_output_zero (T : E →ₗ.[ℝ] E) (hT : T.adjoint = T)
    (e u v : E) (he : (e,0) ∈ T.graph) (huv : (u,v) ∈ T.graph) : cartanCoefficient E e v = 0 := by
  have hTd := (LinearPMap.isSelfAdjoint_def.mpr hT).dense_domain
  have hf : T.IsFormalAdjoint T := by
    have hh := LinearPMap.adjoint_isFormalAdjoint hTd
    rwa [hT] at hh
  obtain ⟨a,ha,hTa⟩ := T.mem_graph_iff.mp he
  obtain ⟨z,hz,hTz⟩ := T.mem_graph_iff.mp huv
  have hh := hf a z
  rw [hTa,inner_zero_left,ha,hTz] at hh
  rw [cartanCoefficient_apply,← hh,zero_div]

theorem cartan_scalar_raw (T : E →ₗ.[ℝ] E) (hT : T.adjoint = T) (e : E) (he : (e,0) ∈ T.graph)
    (d σ ρ M : ℝ) (hσ : σ = 1 ∨ σ = -1) (hdρ : d ≤ ρ) (hM : 0 ≤ M)
    (V : ℝ → E →L[ℝ] E) (hV : AEStronglyMeasurable V HalfMeasure)
    (hVb : ∀ᵐ r : ℝ ∂HalfMeasure, ‖V r‖ ≤ M*Real.exp (-ρ*r))
    (u ut uw : HalfL2 E) (hu : HalfWeak E u ut)
    (hg : ∀ᵐ r : ℝ ∂HalfMeasure, (u r,uw r) ∈ T.graph)
    (hEq : ∀ᵐ r : ℝ ∂HalfMeasure, σ•ut r+uw r+(σ*d)•u r+V r (u r) = 0) :
    ∃ z g G : HalfL2 ℝ,
      ((fun r => z r) =ᵐ[HalfMeasure] fun r => cartanCoefficient E e (u r)) ∧
      HalfRawWeak ℝ (fun r => Real.exp (d*r)*z r) (fun r => g r) ∧
      (∀ᵐ r : ℝ ∂HalfMeasure, G r = Real.exp ((ρ-d)*r)*g r) ∧
      (∀ᵐ r : ℝ ∂HalfMeasure, g r = Real.exp (d*r)*(cartanCoefficient E e (ut r)+d*cartanCoefficient E e (u r))) := by
  let A := cartanCoefficient E e
  let Q : E →L[ℝ] ℝ := (-σ)•A
  let z := (A.compLpL 2 HalfMeasure) u
  let zt := (A.compLpL 2 HalfMeasure) ut
  have hz : (fun r => z r) =ᵐ[HalfMeasure] fun r => A (u r) := A.coeFn_compLpL u
  have hzt : (fun r => zt r) =ᵐ[HalfMeasure] fun r => A (ut r) := A.coeFn_compLpL ut
  have hw : HalfWeak ℝ z zt := halfWeak_map E ℝ A u ut hu
  obtain ⟨g,hgraw⟩ := exponentially_small_forcing_to E ℝ Q d ρ M hdρ hM V hV hVb u
  obtain ⟨G,hGraw⟩ := exponentially_small_forcing_to E ℝ Q ρ ρ M le_rfl hM V hV hVb u
  have hderiv (r : ℝ) : deriv (fun t : ℝ => Real.exp (d*t)) r = d*Real.exp (d*r) := by
    convert (((hasDerivAt_id r).const_mul d).exp).deriv using 1 <;> simp only [id_eq,mul_one]; ring
  have hgd : (fun r => g r) =ᵐ[HalfMeasure] fun r =>
      Real.exp (d*r)*zt r+deriv (fun t : ℝ => Real.exp (d*t)) r*z r := by
    filter_upwards [hgraw,hz,hzt,hg,hEq] with r hgr hzr hztr hgraph heqr
    have hzuw : A (uw r) = 0 := cartanCoefficient_graph_output_zero E T hT e _ _ he hgraph
    have hh := congrArg A heqr
    rw [map_add,map_add,map_add,map_smul,map_smul,map_zero,hzuw,add_zero] at hh
    have hc : (-σ)*A (V r (u r)) = A (ut r)+d*A (u r) := by
      rcases hσ with rfl | rfl <;> norm_num at hh ⊢ <;> linarith only [hh]
    rw [hgr,hderiv,hzr,hztr]
    change Real.exp (d*r)*((-σ)*A (V r (u r))) = _
    rw [hc]
    ring
  have hraw : HalfRawWeak ℝ (fun r => Real.exp (d*r)*z r) (fun r => g r) := by
    apply half_raw_weak_product ℝ (fun t : ℝ => Real.exp (d*t)) (by fun_prop) z zt _ _ hw
    · exact Eventually.of_forall fun r => rfl
    · exact hgd
  have hGG : ∀ᵐ r : ℝ ∂HalfMeasure, G r = Real.exp ((ρ-d)*r)*g r := by
    filter_upwards [hgraw,hGraw] with r hgr hGr
    rw [hGr,hgr]
    change Real.exp (ρ*r)*(Q (V r (u r))) = Real.exp ((ρ-d)*r)*(Real.exp (d*r)*(Q (V r (u r))))
    rw [← mul_assoc,← Real.exp_add]
    congr 2
    ring
  refine ⟨z,g,G,hz,hraw,hGG,?_⟩
  filter_upwards [hgd,hz,hzt] with r hgr hzr hztr
  rw [hgr,hderiv,hzr,hztr]
  ring

end CartanScalarRaw

theorem half_local_exponential_memLp (d : ℝ) (hd : 0 ≤ d) (z : HalfL2 ℝ)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    MemLp (fun r : ℝ => Real.exp (d*r)*z r) 2 (volume.restrict (Ioo a b)) := by
  have hμ : (volume : Measure ℝ).restrict (Ioo a b) ≤ HalfMeasure :=
    Measure.restrict_mono (fun r hr => ha.trans hr.1) le_rfl
  have hz := (Lp.memLp z).mono_measure hμ
  apply hz.of_le_mul
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hz.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with r hr
  change ‖Real.exp (d*r)*z r‖ ≤ Real.exp (d*b)*‖z r‖
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2.le hd)) (norm_nonneg _)

theorem halfRawWeak_congr (F g F' g' : ℝ → ℝ) (hw : HalfRawWeak ℝ F g)
    (hF : F =ᵐ[HalfMeasure] F') (hg : g =ᵐ[HalfMeasure] g') : HalfRawWeak ℝ F' g' := by
  intro φ hφ hc hs x
  have h1 : (∫ r, deriv φ r*inner ℝ x (F' r) ∂HalfMeasure) =
      ∫ r, deriv φ r*inner ℝ x (F r) ∂HalfMeasure := by
    apply integral_congr_ae
    filter_upwards [hF] with r hr
    rw [hr]
  have h2 : (∫ r, φ r*inner ℝ x (g' r) ∂HalfMeasure) =
      ∫ r, φ r*inner ℝ x (g r) ∂HalfMeasure := by
    apply integral_congr_ae
    filter_upwards [hg] with r hr
    rw [hr]
  rw [h1,h2]
  exact hw φ hφ hc hs x


theorem half_deriv_test_integral_zero (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi (0 : ℝ)) :
    (∫ r, deriv φ r ∂HalfMeasure) = 0 := by
  have hz : (∫ r, deriv φ r) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (fun r => (hφ.differentiable (by simp) r).hasDerivAt)
      ((hφ.continuous_deriv (by simp)).integrable_of_hasCompactSupport hc.deriv)
      (hφ.continuous.integrable_of_hasCompactSupport hc)
  rw [← hz,← integral_indicator isOpen_Ioi.measurableSet]
  apply integral_congr_ae
  exact Eventually.of_forall fun r => by
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · exact Set.indicator_of_mem hr _
    · rw [Set.indicator_of_notMem hr]
      symm
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => hr (hs (tsupport_deriv_subset h))

theorem halfWeak_of_raw_offset (F g : ℝ → ℝ) (hw : HalfRawWeak ℝ F g)
    (α : ℝ) (u du : HalfL2 ℝ)
    (hF : F =ᵐ[HalfMeasure] fun r => u r+α)
    (hg : g =ᵐ[HalfMeasure] fun r => du r) : HalfWeak ℝ u du := by
  intro φ hφ hc hs x
  have hh := hw φ hφ hc hs x
  have hi := half_compact_pairing_integrable ℝ u (deriv φ)
    (hφ.continuous_deriv (by simp)) hc.deriv x
  have hic : Integrable (fun r => deriv φ r*(x*α)) HalfMeasure :=
    (((hφ.continuous_deriv (by simp)).integrable_of_hasCompactSupport hc.deriv).mono_measure Measure.restrict_le_self).mul_const _
  have hleft : (∫ r, deriv φ r*inner ℝ x (F r) ∂HalfMeasure) =
      (∫ r, deriv φ r*inner ℝ x (u r) ∂HalfMeasure) := by
    calc
      _ = ∫ r, deriv φ r*inner ℝ x (u r)+deriv φ r*(x*α) ∂HalfMeasure := by
        apply integral_congr_ae
        filter_upwards [hF] with r hr
        rw [hr,Real.inner_apply,Real.inner_apply]
        ring
      _ = _ := by
        rw [integral_add hi hic,integral_mul_const,half_deriv_test_integral_zero φ hφ hc hs,zero_mul,add_zero]
  rw [hleft] at hh
  convert hh using 1
  congr 1
  apply integral_congr_ae
  filter_upwards [hg] with r hr
  rw [hr]

namespace ScalarExponentialTail

theorem weighted_remainder_memLp (κ c A α : ℝ) (hcκ : c < κ) (hA : 0 ≤ A)
    (b : ℝ → ℝ) (hb : Continuous b)
    (hbound : ∀ r : ℝ, 0 < r → |b r-α| ≤ A*Real.exp (-κ*r)) :
    ∃ v : HalfL2 ℝ, (fun r => v r) =ᵐ[HalfMeasure] fun r => Real.exp (c*r)*(b r-α) := by
  have hW := exp_neg_half_memLp (κ-c) (sub_pos.mpr hcκ)
  let W : HalfL2 ℝ := hW.toLp (fun r => Real.exp (-(κ-c)*r))
  have heW : (fun r => W r) =ᵐ[HalfMeasure] fun r => Real.exp (-(κ-c)*r) := hW.coeFn_toLp
  let f : ℝ → ℝ := fun r => Real.exp (c*r)*(b r-α)
  have hfm : AEStronglyMeasurable f HalfMeasure := by
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hb.sub continuous_const)).aestronglyMeasurable
  have hn : ∀ᵐ r : ℝ ∂HalfMeasure, ‖f r‖ ≤ A*‖W r‖ := by
    filter_upwards [heW,ae_restrict_mem isOpen_Ioi.measurableSet] with r hwr hr
    change 0 < r at hr
    change ‖Real.exp (c*r)*(b r-α)‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.norm_eq_abs,hwr,
      Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (c*r)*(A*Real.exp (-κ*r)) :=
        mul_le_mul_of_nonneg_left (hbound r hr) (Real.exp_pos _).le
      _ = _ := by rw [mul_left_comm,← Real.exp_add]; congr 2; ring
  obtain ⟨v,hv,hnv⟩ := lp_of_ae_norm_bound ℝ HalfMeasure f hfm W A hn
  exact ⟨v,hv⟩

theorem weighted_derivative_memLp (κ c : ℝ) (hcκ : c ≤ κ) (g G : HalfL2 ℝ)
    (hG : ∀ᵐ r : ℝ ∂HalfMeasure, G r = Real.exp (κ*r)*g r) :
    ∃ v : HalfL2 ℝ, (fun r => v r) =ᵐ[HalfMeasure] fun r => Real.exp (c*r)*g r := by
  let χ : ℝ → ℝ := fun r => Real.exp ((c-κ)*r)
  have hχ : ∀ᵐ r : ℝ ∂HalfMeasure, ‖χ r‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem isOpen_Ioi.measurableSet] with r hr
    change 0 < r at hr
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcκ) hr.le)
  obtain ⟨v,hv,hn⟩ := scalar_memLp_with_norm ℝ HalfMeasure G χ
    (by exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) 1 hχ
  refine ⟨v,?_⟩
  filter_upwards [hv,hG] with r hvr hGr
  rw [hvr,hGr]
  change Real.exp ((c-κ)*r)*(Real.exp (κ*r)*g r) = _
  rw [← mul_assoc,← Real.exp_add]
  congr 2
  ring

end ScalarExponentialTail


theorem scalar_physical_limit (d κ : ℝ) (hd : 0 ≤ d) (hκ : 0 < κ)
    (z g G : HalfL2 ℝ)
    (hw : HalfRawWeak ℝ (fun r => Real.exp (d*r)*z r) (fun r => g r))
    (hG : ∀ᵐ r : ℝ ∂HalfMeasure, G r = Real.exp (κ*r)*g r) :
    ∃ (α : ℝ) (b : ℝ → ℝ), Continuous b ∧
      ((fun r => Real.exp (d*r)*z r) =ᵐ[HalfMeasure] b) ∧
      Tendsto b atTop (𝓝 α) ∧
      ∀ c : ℝ, 0 < c → c < κ →
        ∃ v vt : HalfL2 ℝ, HalfWeak ℝ v vt ∧
          (∀ᵐ r : ℝ ∂HalfMeasure,
            v r = Real.exp (c*r)*(b r-α) ∧
            vt r = Real.exp (c*r)*(g r+c*(b r-α))) := by
  let gw : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun r => g r)
  have hgw : Integrable gw volume := ScalarExponentialTail.weighted_half_integrable κ hκ g G hG
  have hge : (fun r => g r) =ᵐ[HalfMeasure] gw := by
    filter_upwards [ae_restrict_mem isOpen_Ioi.measurableSet] with r hr
    exact (Set.indicator_of_mem hr _).symm
  have hlocal : ∀ a b : ℝ, 0 < a → a < b → MemLp gw 2 (volume.restrict (Ioo a b)) := by
    intro a b ha hab
    have hμ : (volume : Measure ℝ).restrict (Ioo a b) ≤ HalfMeasure :=
      Measure.restrict_mono (fun r hr => ha.trans hr.1) le_rfl
    exact (memLp_congr_ae ((ae_mono hμ) hge)).mp ((Lp.memLp g).mono_measure hμ)
  have hraw := halfRawWeak_congr _ _ _ _ hw (Eventually.of_forall fun _ => rfl) hge
  obtain ⟨C,hrep,hbc⟩ := ScalarWeakPrimitive.half_raw_scalar_primitive
    (fun r => Real.exp (d*r)*z r) gw hgw (half_local_exponential_memLp d hd z) hlocal hraw
  let b : ℝ → ℝ := fun r => C+∫ t in (1 : ℝ)..r, gw t
  let α : ℝ := C+∫ t in Ioi (1 : ℝ), gw t
  have hlim : Tendsto b atTop (𝓝 α) :=
    tendsto_const_nhds.add (intervalIntegral_tendsto_integral_Ioi 1 hgw.integrableOn tendsto_id)
  have htail (r : ℝ) : b r-α = -(∫ t in Ioi r, gw t) := by
    have hh := intervalIntegral.integral_interval_add_Ioi
      (a := (1 : ℝ)) (b := r) hgw.integrableOn hgw.integrableOn
    dsimp only [b,α]
    linarith only [hh]
  let A : ℝ := (1+(2*κ)⁻¹)*‖G‖
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hbound (r : ℝ) (hr : 0 < r) : |b r-α| ≤ A*Real.exp (-κ*r) := by
    rw [htail,abs_neg]
    exact ScalarExponentialTail.weighted_tail_bound κ hκ g G hG r hr
  obtain ⟨r0,hr0⟩ := ScalarExponentialTail.weighted_remainder_memLp κ 0 A α hκ hA b hbc hbound
  have hr0' : (fun r => r0 r) =ᵐ[HalfMeasure] fun r => b r-α := by simpa only [zero_mul,Real.exp_zero,one_mul] using hr0
  have hrawb : HalfRawWeak ℝ b (fun r => g r) :=
    halfRawWeak_congr _ _ _ _ hw hrep (Eventually.of_forall fun _ => rfl)
  have hweak0 : HalfWeak ℝ r0 g := halfWeak_of_raw_offset b (fun r => g r) hrawb α r0 g (by
    filter_upwards [hr0'] with r hr
    rw [hr]
    ring) (Eventually.of_forall fun _ => rfl)
  refine ⟨α,b,hbc,hrep,hlim,?_⟩
  intro c hc hck
  obtain ⟨v,hv⟩ := ScalarExponentialTail.weighted_remainder_memLp κ c A α hck hA b hbc hbound
  obtain ⟨gc,hgc⟩ := ScalarExponentialTail.weighted_derivative_memLp κ c hck.le g G hG
  let vt : HalfL2 ℝ := gc+c•v
  have hvt : (fun r => vt r) =ᵐ[HalfMeasure] fun r => Real.exp (c*r)*(g r+c*(b r-α)) := by
    filter_upwards [Lp.coeFn_add gc (c•v),Lp.coeFn_smul c v,hgc,hv] with r hr hs hgr hvr
    change vt r = _
    dsimp only [vt]
    rw [hr]
    simp only [Pi.add_apply]
    rw [hs]
    simp only [Pi.smul_apply]
    rw [hgr,hvr]
    change Real.exp (c*r)*g r+c*(Real.exp (c*r)*(b r-α)) = _
    ring
  refine ⟨v,vt,?_,?_⟩
  · apply half_weak_product ℝ (fun r : ℝ => Real.exp (c*r)) (by fun_prop) r0 g v vt hweak0
    · filter_upwards [hv,hr0'] with r hvr hr
      rw [hvr,hr]
      rfl
    · filter_upwards [hvt,hr0'] with r htr hr
      have hdχ : deriv (fun t : ℝ => Real.exp (c*t)) r = c*Real.exp (c*r) := by
        convert (((hasDerivAt_id r).const_mul c).exp).deriv using 1 <;> simp only [id_eq,mul_one]; ring
      rw [htr,hdχ,hr]
      change _ = Real.exp (c*r)*g r+(c*Real.exp (c*r))*(b r-α)
      ring
  · filter_upwards [hv,hvt] with r hvr htr
    exact ⟨hvr,htr⟩


section PhysicalRecombination
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem halfWeak_add (u ut v vt : HalfL2 E) (hu : HalfWeak E u ut) (hv : HalfWeak E v vt) :
    HalfWeak E (u+v) (ut+vt) := by
  intro φ hφ hc hs x
  have h1 := half_compact_pairing_integrable E u (deriv φ) (hφ.continuous_deriv (by simp)) hc.deriv x
  have h2 := half_compact_pairing_integrable E v (deriv φ) (hφ.continuous_deriv (by simp)) hc.deriv x
  have h3 := half_compact_pairing_integrable E ut φ hφ.continuous hc x
  have h4 := half_compact_pairing_integrable E vt φ hφ.continuous hc x
  have hleft : (∫ r, deriv φ r*inner ℝ x ((u+v) r) ∂HalfMeasure) =
      (∫ r, deriv φ r*inner ℝ x (u r) ∂HalfMeasure)+(∫ r, deriv φ r*inner ℝ x (v r) ∂HalfMeasure) := by
    rw [← integral_add h1 h2]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u v] with r hr
    rw [hr]
    simp only [Pi.add_apply,inner_add_right,mul_add]
  have hright : (∫ r, φ r*inner ℝ x ((ut+vt) r) ∂HalfMeasure) =
      (∫ r, φ r*inner ℝ x (ut r) ∂HalfMeasure)+(∫ r, φ r*inner ℝ x (vt r) ∂HalfMeasure) := by
    rw [← integral_add h3 h4]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add ut vt] with r hr
    rw [hr]
    simp only [Pi.add_apply,inner_add_right,mul_add]
  rw [hleft,hright,hu φ hφ hc hs x,hv φ hφ hc hs x]
  ring

theorem reference_physical_limit (T : E →ₗ.[ℝ] E) (hT : T.adjoint = T)
    (e : E) (he : e ≠ 0) (hk : ∀ x : E, (x,0) ∈ T.graph ↔ ∃ a : ℝ, x = a•e)
    (eta : ℝ) (heta : 0 < eta)
    (hgap : ∀ u : T.domain,
      (∀ v : T.domain, T v = 0 → inner ℝ (u : E) (v : E) = 0) → eta*‖(u : E)‖ ≤ ‖T u‖)
    (d σ ρ M : ℝ) (hd : 0 ≤ d) (hdeta : d < eta/4) (hσ : σ = 1 ∨ σ = -1)
    (hdρ : d < ρ) (hM : 0 ≤ M)
    (V : ℝ → E →L[ℝ] E) (hV : AEStronglyMeasurable V HalfMeasure)
    (hVb : ∀ᵐ r : ℝ ∂HalfMeasure, ‖V r‖ ≤ M*Real.exp (-ρ*r))
    (u ut uw : HalfL2 E) (hu : HalfWeak E u ut)
    (hg : ∀ᵐ r : ℝ ∂HalfMeasure, (u r,uw r) ∈ T.graph)
    (hEq : ∀ᵐ r : ℝ ∂HalfMeasure, σ•ut r+uw r+(σ*d)•u r+V r (u r) = 0) :
    ∃ (α : ℝ) (b : ℝ → ℝ), Continuous b ∧
      (∀ᵐ r : ℝ ∂HalfMeasure, b r = cartanCoefficient E e (Real.exp (d*r)•u r)) ∧
      Tendsto b atTop (𝓝 α) ∧
      ∀ c : ℝ, 0 < c → c < eta/2 → c < ρ-d →
      ∃ v vt vw : HalfL2 E, HalfWeak E v vt ∧
        (∀ᵐ r : ℝ ∂HalfMeasure, (v r,vw r) ∈ T.graph) ∧
        (∀ᵐ r : ℝ ∂HalfMeasure,
          v r = Real.exp (c*r)•(Real.exp (d*r)•u r-α•e) ∧
          vt r = Real.exp (c*r)•(Real.exp (d*r)•(ut r+d•u r)+c•(Real.exp (d*r)•u r-α•e)) ∧
          vw r = Real.exp ((c+d)*r)•uw r) := by
  let P := cartanProjection E e
  have hPk : ∀ x : E, (x,0) ∈ T.graph ↔ P x = x := by
    intro x
    rw [hk x]
    constructor
    · rintro ⟨a,rfl⟩
      change cartanCoefficient E e (a•e)•e = a•e
      rw [map_smul,cartanCoefficient_self E e he,smul_eq_mul,mul_one]
    · intro hx
      exact ⟨cartanCoefficient E e x,hx.symm⟩
  have hegraph : (e,0) ∈ T.graph := (hk e).mpr ⟨1,(one_smul ℝ e).symm⟩
  obtain ⟨z,g,G,hz,hraw,hG,hgd⟩ := cartan_scalar_raw E T hT e hegraph
    d σ ρ M hσ hdρ.le hM V hV hVb u ut uw hu hg hEq
  obtain ⟨α,b,hbc,hb,hlim,hscalar⟩ := scalar_physical_limit d (ρ-d) hd (sub_pos.mpr hdρ) z g G hraw hG
  have hbrep : ∀ᵐ r : ℝ ∂HalfMeasure, b r = cartanCoefficient E e (Real.exp (d*r)•u r) := by
    filter_upwards [hb,hz] with r hbr hzr
    rw [← hbr,hzr,map_smul]
    rfl
  refine ⟨α,b,hbc,hbrep,hlim,?_⟩
  intro c hc hceta hcρ
  obtain ⟨vp,vpt,vpw,hvp,hvpg,hvpr⟩ := projected_physical_gain E T hT P
    (cartanProjection_idempotent E e he) (cartanProjection_symmetric E e) hPk eta heta hgap
    d σ ρ M hd hdeta hσ hdρ hM V hV hVb u ut uw hu hg hEq c hc hceta hcρ
  obtain ⟨zs,zst,hzs,hzsr⟩ := hscalar c hc hcρ
  let I : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  let vs := (I.compLpL 2 HalfMeasure) zs
  let vst := (I.compLpL 2 HalfMeasure) zst
  have hvs : HalfWeak E vs vst := halfWeak_map ℝ E I zs zst hzs
  refine ⟨vp+vs,vpt+vst,vpw,halfWeak_add E vp vpt vs vst hvp hvs,?_,?_⟩
  · filter_upwards [hvpg,Lp.coeFn_add vp vs,I.coeFn_compLpL zs] with r hr ha hi
    rw [ha]
    simp only [Pi.add_apply]
    rw [hi]
    change (vp r+zs r•e,vpw r) ∈ T.graph
    have hh := T.graph.add_mem hr (T.graph.smul_mem (zs r) hegraph)
    simpa only [Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero] using hh
  · filter_upwards [hvpr,hzsr,hbrep,hgd,hg,Lp.coeFn_add vp vs,Lp.coeFn_add vpt vst,
      I.coeFn_compLpL zs,I.coeFn_compLpL zst] with r hp hs hbr hgr hgraph ha hat hi hit
    rw [ha,hat]
    simp only [Pi.add_apply]
    rw [hi,hit]
    change vp r+zs r•e = _ ∧ vpt r+zst r•e = _ ∧ vpw r = _
    rw [hp.1,hp.2.1,hp.2.2,hs.1,hs.2,hbr,hgr]
    have hzero := cartanCoefficient_graph_output_zero E T hT e _ _ hegraph hgraph
    dsimp only [P]
    rw [cartanProjection_apply,cartanProjection_apply,map_smul]
    simp only [smul_eq_mul] at *
    have hexp : Real.exp ((d+c)*r) = Real.exp (c*r)*Real.exp (d*r) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp' : Real.exp ((d+c)*r) = Real.exp ((c+d)*r) := by congr 1; ring
    refine ⟨?_,?_,by rw [hexp']⟩
    · rw [hexp]
      all_goals module
    · rw [hexp]
      all_goals module

end PhysicalRecombination


section PhysicalConclusion
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def PhysicalDecayConclusion (T : E →ₗ.[ℝ] E) (e : E) (s : Bool) (eta d ρ : ℝ)
    (u ut uw : HalfL2 E) : Prop :=
  ∃ (α : ℝ) (q : ℝ → E), (s = true → α = 0) ∧
    (∀ᵐ r : ℝ ∂HalfMeasure, q r = Real.exp (d*r)•u r) ∧
    (s = false → ∃ b : ℝ → ℝ, ContinuousOn b (Ioi (0 : ℝ)) ∧
      (∀ᵐ r : ℝ ∂HalfMeasure, b r = inner ℝ e (q r)/‖e‖^2) ∧ Tendsto b atTop (𝓝 α)) ∧
    ∀ c : ℝ, 0 < c → c < min (eta/2) (ρ-d) →
      ∃ v vt vw : HalfL2 E, HalfWeak E v vt ∧
        (∀ᵐ r : ℝ ∂HalfMeasure, (v r,vw r) ∈ T.graph) ∧
        (∀ᵐ r : ℝ ∂HalfMeasure, let rem := q r-α•e
          v r = Real.exp (c*r)•rem ∧
          vt r = Real.exp (c*r)•(Real.exp (d*r)•(ut r+d•u r)+c•rem) ∧
          vw r = Real.exp ((c+d)*r)•uw r)

end PhysicalConclusion

run_cmd mark "THIRD_ORIGINAL_BEGIN"
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
theorem actual_physicalDecayData :
∀ (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hnu : 0 < (n : ℝ))
  (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
    (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
  (z₀ : Circle) (lambda : birthTargetResidueInterval m),
  birthTargetLowerResidue m < lambda.val →
  let K := SourceMarkedFamilyAlignment.sourceRepresentative m
  let E := H K (n : ℝ)
  let T := fun s : Bool => minimalHessian K hnu z₀ (endConnection m hm lambda s).form
    (endConnection m hm lambda s).mem_su2 (endConnection m hm lambda s).smooth
  let e := referenceStabilizerH K hnu z₀
  ∃ eta : ℝ, 0 < eta ∧
  ∀ δ : ℝ, 0 < δ → δ < eta/4 →
  ∀ (s : Bool) (σ : ℝ), (σ = 1 ∨ σ = -1) →
  let d := if s then (0 : ℝ) else δ
  ∀ (ρ M : ℝ), δ < ρ → 0 ≤ M →
  ∀ (V : ℝ → E →L[ℝ] E), AEStronglyMeasurable V HalfMeasure →
    (∀ᵐ r : ℝ ∂HalfMeasure, ‖V r‖ ≤ M*Real.exp (-ρ*r)) →
  ∀ (u ut uw : HalfL2 E), HalfWeak E u ut →
    (∀ᵐ r : ℝ ∂HalfMeasure, (u r,uw r) ∈ (T s).graph) →
    (∀ᵐ r : ℝ ∂HalfMeasure, σ•ut r+uw r+(σ*d)•u r+V r (u r) = 0) →
    PhysicalDecayConclusion E (T s) e s eta d ρ u ut uw := by
  intro m hm n hnu hlarge z₀ lambda hlo
  dsimp only
  let K : Representative := sourceRepresentative m
  let E : Type := H K (n : ℝ)
  let T : Bool → (E →ₗ.[ℝ] E) := fun s => minimalHessian K hnu z₀ (endConnection m hm lambda s).form
    (endConnection m hm lambda s).mem_su2 (endConnection m hm lambda s).smooth
  let e : E := referenceStabilizerH K hnu z₀
  have hdata := common_positive_gap m hm n hnu hlarge z₀ lambda
  let eta : ℝ := Classical.choose hdata
  have heta : 0 < eta := (Classical.choose_spec hdata).1
  have hgap := (Classical.choose_spec hdata).2
  have hkernel := CartanDetails.end_kernel_values m hm n hnu hlarge z₀ lambda hlo
  have he : e ≠ 0 := hkernel.1
  refine ⟨eta,heta,?_⟩
  intro δ hδ hδeta s σ hσ ρ M hρ hM V hV hVb u ut uw hu hg hEq
  change PhysicalDecayConclusion E (T s) e s eta (if s then 0 else δ) ρ u ut uw
  cases s with
  | false =>
    have hT : (T false).adjoint = T false := (end_adjoint_and_compact m hm n hnu hlarge z₀ lambda false).1
    obtain ⟨α,b,hbc,hbr,hlim,hgain⟩ := reference_physical_limit E (T false) hT e he hkernel.2.1
      eta heta (hgap false) δ σ ρ M hδ.le hδeta hσ hρ hM V hV hVb u ut uw hu hg hEq
    refine ⟨α,(fun r => Real.exp (δ*r)•u r),by simp,Eventually.of_forall (fun _ => rfl),?_,?_⟩
    · intro _
      refine ⟨b,hbc.continuousOn,?_,hlim⟩
      simpa only [cartanCoefficient_apply] using hbr
    · intro c hc hcm
      exact hgain c hc (lt_min_iff.mp hcm).1 (lt_min_iff.mp hcm).2
  | true =>
    have hT : (T true).adjoint = T true := (end_adjoint_and_compact m hm n hnu hlarge z₀ lambda true).1
    have hk : ∀ x : E, (x,0) ∈ (T true).graph ↔ (0 : E →L[ℝ] E) x = x := by
      intro x
      rw [hkernel.2.2 x]
      exact eq_comm
    refine ⟨0,(fun r => Real.exp ((0 : ℝ)*r)•u r),by simp,Eventually.of_forall (fun _ => rfl),by simp,?_⟩
    intro c hc hcm
    obtain ⟨v,vt,vw,hv,hvg,hvr⟩ := projected_physical_gain E (T true) hT 0
      (by intro x; simp) (by intro x y; simp) hk eta heta (hgap true)
      0 σ ρ M le_rfl (by linarith only [heta]) hσ (hδ.trans hρ) hM V hV hVb u ut uw hu hg hEq
      c hc (lt_min_iff.mp hcm).1 (lt_min_iff.mp hcm).2
    refine ⟨v,vt,vw,hv,hvg,?_⟩
    simpa only [ite_true,ContinuousLinearMap.zero_apply,sub_zero,zero_add,add_zero,zero_mul,
      Real.exp_zero,one_smul,zero_smul] using hvr

set_option maxHeartbeats 500000 in
theorem original_rc_physical_dual_has_reference_cartan_limit_and_decaying_remainder :
    original_rc_physical_dual_has_reference_cartan_limit_and_decaying_remainderExpected := by
  exact actual_physicalDecayData
run_cmd mark "THIRD_ORIGINAL_END"

end KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay
