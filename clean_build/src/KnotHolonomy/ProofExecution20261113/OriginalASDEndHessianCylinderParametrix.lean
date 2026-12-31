import KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
import KnotHolonomy.ProofExecution20261021.SourceNormalizedBNativeConsumers
import KnotHolonomy.ProofExecution20261021.SourceNativeCollarGaugeTransport
import KnotHolonomy.ProofExecution20261021.SourceActualOriginalPhiSupply
import KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport
import KnotHolonomy.ProofExecution20261021.SourceGenericRealTimeInverse
import KnotHolonomy.ProofExecution20261021.SourceGenericEndpointShiftCoercivity
import KnotHolonomy.ProofExecution20261113.OriginalTwoEndWeightedASDOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich
import KnotHolonomy.ProofExecution20261113.OriginalASDCutoffCommutatorRealization
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Compact.Basic

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Handoff20261011 ActualTargetBirthInputs TargetConvention KnotHolonomy.Dots.Development SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection FlatCorrespondence SingularAnalysis SingularAnalysis.FixedCone FixedConeBridge FixedConeFamilyBridge KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113 ChernSimonsFunctional SourceMarkedFamilyAlignment SourceGenericRealTimeInverse Task0606TimeConvolution
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace ENNReal

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix


attribute [local instance] KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 300000

def original_rc_normalized_native_hessian_has_its_maximal_domain_and_kernelExpected : Prop :=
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
  let D := fun s : Bool =>
    nativeClosedGraph K hnu z₀ (A s).form (A s).mem_su2 (A s).smooth

  let cartan := referenceStabilizerH K hnu z₀
  (∀ s : Bool,
    IsSelfAdjoint (T s) ∧
    maximalHessian K hnu z₀ (A s).form (A s).mem_su2 (A s).smooth = T s ∧
    (∀ u v : E, (u,v) ∈ (T s).graph ↔
      (u,v) ∈ nativeWeakHessianGraph K hnu z₀ (A s).form (A s).mem_su2 (A s).smooth) ∧
    IsCompactOperator (nativeGraphValue K hnu z₀ (A s).form (A s).mem_su2 (A s).smooth :
      D s → E)) ∧
  cartan ≠ (0 : E) ∧
  (∀ u : E, (u, 0) ∈ (T false).graph ↔ ∃ c : ℝ, u = c • cartan) ∧
  (∀ u : E, (u, 0) ∈ (T true).graph ↔ u = 0) ∧
  ∃ eta : ℝ, 0 < eta ∧
    ∀ s : Bool, ∀ u : (T s).domain,
      (∀ v : (T s).domain, T s v = 0 → inner ℝ (u : E) (v : E) = 0) →
      eta * ‖(u : E)‖ ≤ ‖T s u‖

def original_rc_shifted_cylinder_inverses_supply_both_end_slotsExpected : Prop :=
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
  let D := fun s : Bool =>
    nativeClosedGraph K hnu z₀ (A s).form (A s).mem_su2 (A s).smooth

  let L := TimeL2 E
  ∃ eta : ℝ, 0 < eta ∧
    ∀ (delta : ℝ), 0 < delta → delta < eta / 2 →
    ∀ (sig : Bool → ℝ), (∀ s, sig s = 1 ∨ sig s = -1) →
    let shift := fun s : Bool => if s then (0 : ℝ) else -delta
    let kap := fun s : Bool => if s then eta else delta
    ∀ s : Bool,
      (∀ v : (T s).domain,
        kap s * ‖(v : E)‖ ≤ ‖T s v + shift s • (v : E)‖) ∧
      (∀ a : ℝ, |a| < kap s →
        ∃ Q : E →L[ℝ] E,
          ‖Q‖ ≤ (kap s - |a|)⁻¹ ∧
          (∀ f : E, (Q f, f + (a - shift s) • Q f) ∈ (T s).graph) ∧
          (∀ u v : E, (u,v) ∈ (T s).graph → Q (v + (shift s - a) • u) = u)) ∧
      ∃ X : ClosedSubmodule ℝ (L × L × L),
        (∀ v : L × L × L, v ∈ X.toSubmodule ↔
          Task0606GenericRegularity.WeakTimeDerivative E v.1 v.2.1 ∧
          (∀ᵐ r : ℝ ∂(volume : Measure ℝ), (v.1 r,v.2.2 r) ∈ (T s).graph)) ∧
        ∃ (P : X →L[ℝ] L) (R : L →L[ℝ] X),
          (∀ v : X, let u := (v : L × L × L)
            P v = sig s • u.2.1 + u.2.2 + shift s • u.1) ∧
          R.comp P = ContinuousLinearMap.id ℝ X ∧
          P.comp R = ContinuousLinearMap.id ℝ L ∧
          (∀ f : L, let v := (R f : L × L × L)
            ‖v.1‖ ≤ (kap s)⁻¹ * ‖f‖ ∧ ‖v.2.1‖ ≤ ‖f‖ ∧
            ‖v.2.2 + shift s • v.1‖ ≤ ‖f‖) ∧
          IsCompactOperator ((ContinuousLinearMap.id ℝ X - R.comp P) : X →L[ℝ] X) ∧
          IsCompactOperator ((ContinuousLinearMap.id ℝ L - P.comp R) : L →L[ℝ] L) ∧
          ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ r, |χ r| ≤ 1) →
            HasCompactSupport (deriv χ) →
            ∃ (Xχ : X →L[ℝ] X) (Mχ : L →L[ℝ] L) (Cχ : X →L[ℝ] L),
              (∀ f : L, (fun r : ℝ => Mχ f r) =ᵐ[volume] fun r => χ r • f r) ∧
              (∀ v : X, let u := (v : L × L × L); let w := (Xχ v : L × L × L)
                (fun r : ℝ => w.1 r) =ᵐ[volume] (fun r => χ r • u.1 r) ∧
                (fun r : ℝ => w.2.1 r) =ᵐ[volume]
                  (fun r => χ r • u.2.1 r + deriv χ r • u.1 r) ∧
                (fun r : ℝ => w.2.2 r) =ᵐ[volume] (fun r => χ r • u.2.2 r)) ∧
              (∀ v : X, (fun r : ℝ => Cχ v r) =ᵐ[volume]
                fun r => (sig s * deriv χ r) • (v : L × L × L).1 r) ∧
              P.comp Xχ = Mχ.comp P + Cχ ∧
              IsCompactOperator (Cχ : X → L) ∧
              (∀ r₀ : ℝ, 0 < r₀ → (∀ r ≤ r₀, χ r = 0) →
                let muPos := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
                let Lpos := Lp E 2 muPos
                ∃ (extend : Lpos →L[ℝ] L) (restrict : L →L[ℝ] Lpos)
                  (extendJet : X →L[ℝ] X),
                  (∀ f : Lpos, (fun r : ℝ => extend f r) =ᵐ[volume]
                    fun r => if 0 < r then χ r • f r else 0) ∧
                  (∀ f : L, (fun r : ℝ => restrict f r) =ᵐ[muPos] fun r => f r) ∧
                  extend.comp restrict = Mχ ∧ extendJet = Xχ)


run_cmd Lean.logInfo "AGY18:ENDPOINT_DOMAINS_BEGIN_NOT_PASS"

/-- The two actual normalized SOURCE connections. -/
def endConnection (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) (s : Bool) :
    ChernSimonsFunctional.SmoothForm (sourceRepresentative m) :=
  if s then SourceOriginalCollarGaugeNormalization.residueB m hm lambda
  else SourceOriginalCollarGaugeNormalization.referenceB m hm lambda.val

/-- Parent results are applied to the literal original connections. -/
theorem end_adjoint_and_compact
    (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hnu : 0 < (n : ℝ))
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (z₀ : Circle) (lambda : birthTargetResidueInterval m) (s : Bool) :
    let K := sourceRepresentative m
    let A := endConnection m hm lambda s
    (minimalHessian K hnu z₀ A.form A.mem_su2 A.smooth).adjoint =
      minimalHessian K hnu z₀ A.form A.mem_su2 A.smooth ∧
    IsCompactOperator (nativeGraphValue K hnu z₀ A.form A.mem_su2 A.smooth) := by
  cases s with
  | false =>
      exact (SourceNormalizedBNativeConsumers.reference_endpoint_native
        m hm hnu z₀ hlarge lambda).2
  | true =>
      exact (SourceNormalizedBNativeConsumers.residue_endpoint_native
        m hm hnu z₀ hlarge lambda).2

/-- Literal maximal weak graph equals the minimal graph, with compact inclusion. -/
theorem end_maximal_domain
    (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hnu : 0 < (n : ℝ))
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (z₀ : Circle) (lambda : birthTargetResidueInterval m) (s : Bool) :
    let K := sourceRepresentative m
    let A := endConnection m hm lambda s
    let T := minimalHessian K hnu z₀ A.form A.mem_su2 A.smooth
    IsSelfAdjoint T ∧ maximalHessian K hnu z₀ A.form A.mem_su2 A.smooth = T ∧
      (∀ u v : H K (n : ℝ), (u,v) ∈ T.graph ↔
        (u,v) ∈ nativeWeakHessianGraph K hnu z₀ A.form A.mem_su2 A.smooth) ∧
      IsCompactOperator (nativeGraphValue K hnu z₀ A.form A.mem_su2 A.smooth) := by
  dsimp only
  obtain ⟨hSA, hc⟩ := end_adjoint_and_compact m hm n hnu hlarge z₀ lambda s
  have hmax := (native_minimalHessian_adjoint_eq_maximal (sourceRepresentative m)
    hnu z₀ (endConnection m hm lambda s).form
    (endConnection m hm lambda s).mem_su2 (endConnection m hm lambda s).smooth).symm.trans hSA
  refine ⟨LinearPMap.isSelfAdjoint_def.mpr hSA, hmax, ?_, hc⟩
  intro u v
  have hw := maximalHessian_graph (sourceRepresentative m) hnu z₀
    (endConnection m hm lambda s).form
    (endConnection m hm lambda s).mem_su2 (endConnection m hm lambda s).smooth
  have hg := congrArg
    (fun V : H (sourceRepresentative m) (n : ℝ) →ₗ.[ℝ]
      H (sourceRepresentative m) (n : ℝ) =>
      (V.graph : Set (H (sourceRepresentative m) (n : ℝ) ×
        H (sourceRepresentative m) (n : ℝ)))) hmax.symm
  exact Iff.of_eq (congrArg (fun S : Set (H (sourceRepresentative m) (n : ℝ) ×
    H (sourceRepresentative m) (n : ℝ)) => (u,v) ∈ S) (hg.trans hw))

run_cmd Lean.logInfo "AGY18:ENDPOINT_DOMAINS_END_NOT_PASS"

/- Source reuse of the elementary compact-graph argument in
Handoff20261011/ClosedGraphCompactRange.lean. That compiled module is absent
from the fixed AGY18 import closure. No parent object is rebuilt or modified. -/
namespace GraphGap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The literal first projection from the closed relation, with its existing graph norm. -/
def closedGraphValue (G : ClosedSubmodule ℝ (E × E)) : G →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E E).comp G.toSubmodule.subtypeL

/-- The literal output projection from that same relation. -/
def closedGraphOutput (G : ClosedSubmodule ℝ (E × E)) : G →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ E E).comp G.toSubmodule.subtypeL

/-- Kernel values live in the original Hilbert space, not in a renormed first domain. -/
def closedGraphValueKernel (G : ClosedSubmodule ℝ (E × E)) : ClosedSubmodule ℝ E :=
  G.comap (ContinuousLinearMap.inl ℝ E E)

/-- Compact inclusion and a closed graph force a value-norm estimate off the actual kernel. -/
theorem closedGraph_orthogonal_coercive (G : ClosedSubmodule ℝ (E × E))
    (hc : IsCompactOperator (closedGraphValue G)) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : G,
      g.val.1 ∈ (closedGraphValueKernel G).toSubmoduleᗮ →
      ‖g.val.1‖ ≤ C * ‖g.val.2‖ := by
  classical
  by_contra hgap
  push_neg at hgap
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ g : G,
      ‖g.val.1‖ = 1 ∧ g.val.1 ∈ (closedGraphValueKernel G).toSubmoduleᗮ ∧
      ‖g.val.2‖ < ε := by
    intro ε hε
    obtain ⟨g, hgo, hg⟩ := hgap ε⁻¹ (inv_pos.mpr hε)
    have hgpos : 0 < ‖g.val.1‖ :=
      lt_of_le_of_lt (mul_nonneg (inv_nonneg.mpr hε.le) (norm_nonneg _)) hg
    have hgne : ‖g.val.1‖ ≠ 0 := ne_of_gt hgpos
    refine ⟨‖g.val.1‖⁻¹ • g, ?_, ?_, ?_⟩
    · change ‖‖g.val.1‖⁻¹ • g.val.1‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgpos), inv_mul_cancel₀ hgne]
    · exact ((closedGraphValueKernel G).toSubmoduleᗮ).smul_mem _ hgo
    · change ‖‖g.val.1‖⁻¹ • g.val.2‖ < ε
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgpos)]
      have hscaled : ‖g.val.2‖ < ε * ‖g.val.1‖ := by
        have ht := mul_lt_mul_of_pos_left hg hε
        simpa only [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hε), one_mul] using ht
      calc
        ‖g.val.1‖⁻¹ * ‖g.val.2‖ < ‖g.val.1‖⁻¹ * (ε * ‖g.val.1‖) :=
          mul_lt_mul_of_pos_left hscaled (inv_pos.mpr hgpos)
        _ = ε := by rw [mul_left_comm, inv_mul_cancel₀ hgne, mul_one]
  obtain ⟨φ, hφanti, hφpos, hφ⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hx (n : ℕ) : ∃ g : G,
      ‖g.val.1‖ = 1 ∧ g.val.1 ∈ (closedGraphValueKernel G).toSubmoduleᗮ ∧
      ‖g.val.2‖ < φ n := hsmall (φ n) (hφpos n)
  choose x hxnorm hxortho hxout using hx
  have hxbound (n : ℕ) : ‖x n‖ ≤ max 1 (φ 0) := by
    change max ‖(x n).val.1‖ ‖(x n).val.2‖ ≤ max 1 (φ 0)
    rw [hxnorm n]
    exact max_le_max le_rfl ((hxout n).le.trans (hφanti.antitone (Nat.zero_le n)))
  have hxzero : Tendsto (fun n => (x n).val.2) atTop (𝓝 (0 : E)) :=
    squeeze_zero_norm (fun n => (hxout n).le) hφ
  obtain ⟨S, hS, hScover⟩ := hc.image_closedBall_subset_compact (max 1 (φ 0))
  obtain ⟨u, _huS, ψ, hψ, hlimit⟩ := hS.tendsto_subseq
    (x := fun n => (x n).val.1)
    (fun n => hScover ⟨x n, by simpa using hxbound n, rfl⟩)
  have hukernel : u ∈ closedGraphValueKernel G := by
    change (u, (0 : E)) ∈ G
    exact G.isClosed.mem_of_tendsto
      (hlimit.prodMk_nhds (hxzero.comp hψ.tendsto_atTop))
      (Filter.Eventually.of_forall (fun n => (x (ψ n)).property))
  have huortho : u ∈ (closedGraphValueKernel G).toSubmoduleᗮ :=
    (Submodule.isClosed_orthogonal _).mem_of_tendsto hlimit
      (Filter.Eventually.of_forall (fun n => hxortho (ψ n)))
  have hunorm : ‖u‖ = 1 := by
    apply tendsto_nhds_unique hlimit.norm
    simpa only [Function.comp_def, hxnorm] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have huzero : u = 0 := inner_self_eq_zero.mp (huortho u hukernel)
  exact zero_ne_one (by simpa only [huzero, norm_zero] using hunorm)


end GraphGap

/-- A gap for each literal Hessian on the orthogonal complement of its kernel. -/
theorem end_positive_gap
    (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hnu : 0 < (n : ℝ))
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (z₀ : Circle) (lambda : birthTargetResidueInterval m) (s : Bool) :
    let K := sourceRepresentative m
    let A := endConnection m hm lambda s
    let T := minimalHessian K hnu z₀ A.form A.mem_su2 A.smooth
    ∃ eta : ℝ, 0 < eta ∧ ∀ u : T.domain,
      (∀ v : T.domain, T v = 0 → inner ℝ (u : H K (n : ℝ)) (v : H K (n : ℝ)) = 0) →
      eta * ‖(u : H K (n : ℝ))‖ ≤ ‖T u‖ := by
  dsimp only
  let K := sourceRepresentative m
  let A := endConnection m hm lambda s
  let T := minimalHessian K hnu z₀ A.form A.mem_su2 A.smooth
  let G := nativeClosedGraph K hnu z₀ A.form A.mem_su2 A.smooth
  have hc : IsCompactOperator (GraphGap.closedGraphValue G) :=
    (end_adjoint_and_compact m hm n hnu hlarge z₀ lambda s).2
  obtain ⟨C, hC, hbound⟩ := GraphGap.closedGraph_orthogonal_coercive G hc
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  intro u hu
  let g : G := ⟨((u : H K (n : ℝ)), T u), T.mem_graph u⟩
  have horth : g.val.1 ∈ (GraphGap.closedGraphValueKernel G).toSubmoduleᗮ := by
    intro k hk
    have hkg : (k, (0 : H K (n : ℝ))) ∈ T.graph := hk
    obtain ⟨v, hv, hTv⟩ := T.mem_graph_iff.mp hkg
    have h := hu v hTv
    exact (real_inner_comm _ _).trans (by simpa only [hv] using h)
  have h := hbound g horth
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hC.le)).trans_eq
    (by simp only [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]; rfl)

run_cmd Lean.logInfo "AGY18:INDIVIDUAL_GAPS_END_NOT_PASS"

/-- A single positive gap works for both ends. -/
theorem common_positive_gap
    (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hnu : 0 < (n : ℝ))
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (z₀ : Circle) (lambda : birthTargetResidueInterval m) :
    let K := sourceRepresentative m
    let T := fun s => minimalHessian K hnu z₀ (endConnection m hm lambda s).form
      (endConnection m hm lambda s).mem_su2 (endConnection m hm lambda s).smooth
    ∃ eta : ℝ, 0 < eta ∧ ∀ s : Bool, ∀ u : (T s).domain,
      (∀ v : (T s).domain, T s v = 0 → inner ℝ (u : H K (n : ℝ)) (v : H K (n : ℝ)) = 0) →
      eta * ‖(u : H K (n : ℝ))‖ ≤ ‖T s u‖ := by
  dsimp only
  obtain ⟨a, ha, hga⟩ := end_positive_gap m hm n hnu hlarge z₀ lambda false
  obtain ⟨b, hb, hgb⟩ := end_positive_gap m hm n hnu hlarge z₀ lambda true
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro s u hu
  cases s with
  | false => exact (mul_le_mul_of_nonneg_right (min_le_left a b) (norm_nonneg _)).trans (hga u hu)
  | true => exact (mul_le_mul_of_nonneg_right (min_le_right a b) (norm_nonneg _)).trans (hgb u hu)

run_cmd Lean.logInfo "AGY18:ACTUAL_KERNELS_BEGIN_NOT_PASS"

/-- Restriction of an actual graph conjugacy to its value kernels. -/
def graphKernelEquiv {E : Type} [AddCommGroup E] [Module ℝ E]
    (T S : E →ₗ.[ℝ] E) (U : E ≃ₗ[ℝ] E)
    (hgraph : ∀ x y : E, (x,y) ∈ T.graph ↔ (U x,U y) ∈ S.graph) :
    T.ker ≃ₗ[ℝ] S.ker where
  toFun x := ⟨U x.val, by
    apply (Task0608KernelClasses.partial_kernel_iff_zero_graph S _).mpr
    have h := (hgraph x.val 0).mp
      ((Task0608KernelClasses.partial_kernel_iff_zero_graph T _).mp x.property)
    simpa only [map_zero] using h⟩
  invFun y := ⟨U.symm y.val, by
    apply (Task0608KernelClasses.partial_kernel_iff_zero_graph T _).mpr
    apply (hgraph (U.symm y.val) 0).mpr
    simpa only [U.apply_symm_apply, map_zero] using
      (Task0608KernelClasses.partial_kernel_iff_zero_graph S _).mp y.property⟩
  left_inv x := Subtype.ext (U.symm_apply_apply x.val)
  right_inv x := Subtype.ext (U.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (U.map_add x.val y.val)
  map_smul' c x := Subtype.ext (U.map_smul c x.val)

/-- Only finite target factors are used to transfer their rank. -/
theorem rank_from_product {V X Y : Type}
    [AddCommGroup V] [Module ℝ V]
    [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (e : V ≃ₗ[ℝ] X × Y) (hX : FiniteDimensional ℝ X)
    (hY : FiniteDimensional ℝ Y) (a b : ℕ)
    (ha : Module.finrank ℝ X = a) (hb : Module.finrank ℝ Y = b) :
    FiniteDimensional ℝ V ∧ Module.finrank ℝ V = a + b := by
  letI := hX
  letI := hY
  refine ⟨FiniteDimensional.of_injective e.toLinearMap e.injective, ?_⟩
  exact e.finrank_eq.trans (by rw [Module.finrank_prod, ha, hb])

/-- R and C kernel dimensions, transported through the literal source graphs. -/
theorem end_kernel_dimensions
    (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hnu : 0 < (n : ℝ))
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (z₀ : Circle) (lambda : birthTargetResidueInterval m)
    (hlo : birthTargetLowerResidue m < lambda.val) :
    let K := sourceRepresentative m
    let T := fun s => minimalHessian K hnu z₀ (endConnection m hm lambda s).form
      (endConnection m hm lambda s).mem_su2 (endConnection m hm lambda s).smooth
    (FiniteDimensional ℝ (T false).ker ∧ Module.finrank ℝ (T false).ker = 1) ∧
    (FiniteDimensional ℝ (T true).ker ∧ Module.finrank ℝ (T true).ker = 0) := by
  dsimp only
  let K := sourceRepresentative m
  let AR := SourceNFScalarReadbackV2.sourceReferenceAF m hm lambda.val
  let AF := SourceNFScalarReadbackV2.sourceResidueAF m hm lambda
  let TR := minimalHessian K hnu z₀ AR.form AR.mem_su2 AR.smooth
  let TF := minimalHessian K hnu z₀ AF.form AF.mem_su2 AF.smooth
  let BR := SourceOriginalCollarGaugeNormalization.referenceB m hm lambda.val
  let BF := SourceOriginalCollarGaugeNormalization.residueB m hm lambda
  let SR := minimalHessian K hnu z₀ BR.form BR.mem_su2 BR.smooth
  let SF := minimalHessian K hnu z₀ BF.form BF.mem_su2 BF.smooth
  rcases (SourceActualOriginalPhiSupply.actual_source_original_phi m hm n hnu hlarge z₀).2
    lambda hlo with ⟨⟨eF⟩, ⟨eR⟩⟩
  let eRT := eR.trans (SourceAdjointH1Transport.nativeCohomologyProductEquiv m hm
    (FullContracts20261013.HonestLift.retainedReference m hm lambda)
    (SourceCanonicalHolonomyReadback.retainedReference_flat m hm lambda)).symm
  let eFT := eF.trans (SourceAdjointH1Transport.nativeCohomologyProductEquiv m hm
    (FullContracts20261013.HonestLift.retainedFull m hm lambda)
    (SourceCanonicalHolonomyReadback.retainedFull_flat m hm lambda)).symm
  let UR := SourceNativeCollarGaugeTransport.l2Gauge (n : ℝ)
    (SourceNativeCollarGaugeTransport.referenceGauge m hm lambda.val)
  let UF := SourceNativeCollarGaugeTransport.l2Gauge (n : ℝ)
    (SourceNativeCollarGaugeTransport.residueGauge m hm lambda)
  let eRG : TR.ker ≃ₗ[ℝ] SR.ker := graphKernelEquiv TR SR UR.toLinearEquiv
    (fun x y => (SourceNativeCollarGaugeTransport.referenceGraph_transport
      m hm lambda.val hnu z₀).1 (x,y))
  let eFG : TF.ker ≃ₗ[ℝ] SF.ker := graphKernelEquiv TF SF UF.toLinearEquiv
    (fun x y => (SourceNativeCollarGaugeTransport.residueGraph_transport
      m hm lambda hnu z₀).1 (x,y))
  let eRall := eRG.symm.trans ((Task0608KernelClasses.domainKernelEquiv TR).symm.trans eRT)
  let eFall := eFG.symm.trans ((Task0608KernelClasses.domainKernelEquiv TF).symm.trans eFT)
  have hR := target_reference_full_chamber_native_cohomology
    m hm lambda.val hlo lambda.property.2
  have hRfd := FiniteDimensional.of_finrank_pos
    (hR.1.symm ▸ (by decide : 0 < (1 : ℕ)))
  have hRbot : BirthMeridionalCohomology.meridionalH1Image
      (SourceCanonicalHolonomyReadback.nativeTargetRepresentation m hm
        (FullContracts20261013.HonestLift.retainedReference m hm lambda)
        (SourceCanonicalHolonomyReadback.retainedReference_flat m hm lambda))
      (targetBasedMeridian m) = ⊥ := hR.2.1
  have hR1fd : FiniteDimensional ℝ (BirthMeridionalCohomology.meridionalH1Image
      (SourceCanonicalHolonomyReadback.nativeTargetRepresentation m hm
        (FullContracts20261013.HonestLift.retainedReference m hm lambda)
        (SourceCanonicalHolonomyReadback.retainedReference_flat m hm lambda))
      (targetBasedMeridian m)) := by
    change FiniteDimensional ℝ (BirthMeridionalCohomology.meridionalH1Image _ _)
    rw [hRbot]
    infer_instance
  have hR1rank : Module.finrank ℝ (BirthMeridionalCohomology.meridionalH1Image
      (SourceCanonicalHolonomyReadback.nativeTargetRepresentation m hm
        (FullContracts20261013.HonestLift.retainedReference m hm lambda)
        (SourceCanonicalHolonomyReadback.retainedReference_flat m hm lambda))
      (targetBasedMeridian m)) = 0 := by
    change Module.finrank ℝ (BirthMeridionalCohomology.meridionalH1Image _ _) = 0
    rw [hRbot]
    simp
  have hr := rank_from_product eRall hRfd hR1fd 1 0 hR.1 hR1rank
  have hF := target_full_residue_native_cohomology m hm lambda hlo
  rw [← SourceCanonicalHolonomyReadback.retainedFull_holonomy m hm lambda] at hF
  have hf := rank_from_product eFall hF.1 hF.2.2.2.1 0 0 hF.2.1 hF.2.2.2.2.1
  exact ⟨hr, hf⟩

namespace CartanDetails
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open SU2HilbertTrace
attribute [local instance] nativeSU2Module
local notation "Hmat" => KnotHolonomy.Analysis.SU2AngularConnection.H

/-- Pullback and the fixed Weyl frame keep the reference in the Cartan line. -/
theorem source_reference_diagonal (m : ℕ) (hm : 2 ≤ m) (omega : ℝ)
    (p : Complement (sourceRepresentative m)) (v : TangentSpace (𝓡 3) p) :
    ∃ r : ℝ, (SourceNFScalarReadbackV2.sourceReferenceAF m hm omega).form p v = r • Hmat := by
  obtain ⟨r, hr⟩ := flatAbelianReference_diagonal (targetRepresentative m)
    (targetBaseline m hm).form (targetBaseline m hm).diagonal
    (birthReferenceFrequency m) omega (fixedComplementDiffeomorph m hm p)
    (mfderiv (𝓡 3) (𝓡 3) (fixedComplementDiffeomorph m hm) p v)
  refine ⟨-r, ?_⟩
  dsimp only [SourceNFScalarReadbackV2.sourceReferenceAF]
  rw [SourceNativePullbackNaturality.framedPullback_apply]
  change (SourceExistingFamilyTransport.sourceWeyl : Matrix2) *
    targetReferenceForm m hm omega (fixedComplementDiffeomorph m hm p)
      (mfderiv (𝓡 3) (𝓡 3) (fixedComplementDiffeomorph m hm) p v) *
      ((SourceExistingFamilyTransport.sourceWeyl⁻¹ : SU2) : Matrix2) = (-r) • Hmat
  change targetReferenceForm m hm omega (fixedComplementDiffeomorph m hm p)
    (mfderiv (𝓡 3) (𝓡 3) (fixedComplementDiffeomorph m hm) p v) = r • Hmat at hr
  rw [hr]
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    SourceExistingFamilyTransport.sourceWeyl_conjugate_H, smul_neg, neg_smul]

/-- The actual diagonal normalizing gauge keeps that same Cartan line. -/
theorem normalized_reference_diagonal (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (p : Complement (sourceRepresentative m)) (v : TangentSpace (𝓡 3) p) :
    ∃ r : ℝ, (SourceOriginalCollarGaugeNormalization.referenceB m hm lambda.val).form p v = r • Hmat := by
  let Q := SourceOriginalCollarGaugeNormalization.globalCorrection m hm lambda.val
    (targetReferenceBeta m hm lambda.val)
  have hQ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) Q p :=
    (SourceOriginalCollarGaugeNormalization.globalCorrection_contMDiff m hm lambda.val
      (targetReferenceBeta m hm lambda.val)
      ((targetReferenceBeta_joint_contMDiff m hm).comp
        (contMDiff_id.prodMk contMDiff_const))).mdifferentiableAt (by simp)
  obtain ⟨r, hr⟩ := source_reference_diagonal m hm lambda.val p v
  refine ⟨r - mvfderiv (𝓡 3) Q p v, ?_⟩
  have hi : (KnotHolonomy.Family.SU2Characters.meridian (Q p) : Matrix2) *
      ((KnotHolonomy.Family.SU2Characters.meridian (Q p))⁻¹ : SU2) = 1 := by
    change ((KnotHolonomy.Family.SU2Characters.meridian (Q p) *
      (KnotHolonomy.Family.SU2Characters.meridian (Q p))⁻¹ : SU2) : Matrix2) = 1
    simp
  change manifoldGaugeTransform (𝓡 3) (SourceNFScalarReadbackV2.sourceReferenceAF m hm lambda.val).form
    (fun q => KnotHolonomy.Family.SU2Characters.meridian (Q q)) p v = _
  rw [manifoldGaugeTransform_apply, meridianMatrix_mvfderiv (𝓡 3) hQ v, hr]
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    meridianMatrix_mul_H, mul_assoc, hi, mul_one, sub_smul]

/-- A smooth constant Cartan section is admitted by the actual compact core. -/
theorem normalized_cartan_in_kernel (m : ℕ) (hm : 2 ≤ m) (n : ℕ)
    (hnu : 0 < (n : ℝ)) (z₀ : Circle) (lambda : birthTargetResidueInterval m) :
    (referenceStabilizerH (sourceRepresentative m) hnu z₀, 0) ∈
      (minimalHessian (sourceRepresentative m) hnu z₀
        (endConnection m hm lambda false).form
        (endConnection m hm lambda false).mem_su2
        (endConnection m hm lambda false).smooth).graph := by
  let K := sourceRepresentative m
  let B := endConnection m hm lambda false
  have hpar (p : Complement K) :
      hilbertNativeAdjointConnection (𝓡 3) B.form B.mem_su2 (referenceSmoothSection K) p = 0 := by
    ext v
    change hilbertNativeAdjointConnection (𝓡 3) B.form B.mem_su2
      (fun _ => toActual.symm (⟨Hmat, H_mem_su2⟩ : su2)) p v = 0
    rw [hilbertNativeAdjointConnection_fromActual (𝓡 3) _ _ _ p v mdifferentiableAt_const]
    have hz : nativeAdjointConnection (𝓡 3) B.form B.mem_su2
        (fun _ => (⟨Hmat, H_mem_su2⟩ : su2)) p v = 0 := by
      rw [nativeAdjointConnection_apply]
      simp only [mvfderiv_const, zero_apply, zero_add]
      apply Subtype.ext
      change B.form p v * Hmat - Hmat * B.form p v = 0
      obtain ⟨r, hr⟩ := normalized_reference_diagonal m hm lambda p v
      change B.form p v = r • Hmat at hr
      rw [hr]
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, sub_self]
    rw [hz, map_zero]
  have hg := smoothParallel_mem_closedCompactHessianGraph K hnu z₀ B.form B.mem_su2 B.smooth
    (referenceSmoothSection K) hpar 1 (fun _ => referenceColor_norm)
  change (referenceStabilizerH K hnu z₀, 0) ∈
    ((minimalHessian K hnu z₀ B.form B.mem_su2 B.smooth).graph : Set (H K (n : ℝ) × H K (n : ℝ)))
  rw [minimalHessian_graph]
  exact hg

/-- Kernel vectors keep their literal value in the original H. -/
theorem end_kernel_values
    (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hnu : 0 < (n : ℝ))
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (z₀ : Circle) (lambda : birthTargetResidueInterval m)
    (hlo : birthTargetLowerResidue m < lambda.val) :
    let K := sourceRepresentative m
    let E := H K (n : ℝ)
    let T := fun s => minimalHessian K hnu z₀ (endConnection m hm lambda s).form
      (endConnection m hm lambda s).mem_su2 (endConnection m hm lambda s).smooth
    let cartan := referenceStabilizerH K hnu z₀
    cartan ≠ (0 : E) ∧
      (∀ u : E, (u,0) ∈ (T false).graph ↔ ∃ c : ℝ, u = c • cartan) ∧
      (∀ u : E, (u,0) ∈ (T true).graph ↔ u = 0) := by
  dsimp only
  let K := sourceRepresentative m
  let E := H K (n : ℝ)
  let T := fun s => minimalHessian K hnu z₀ (endConnection m hm lambda s).form
    (endConnection m hm lambda s).mem_su2 (endConnection m hm lambda s).smooth
  let cartan := referenceStabilizerH K hnu z₀
  have hne : cartan ≠ (0 : E) := referenceStabilizerH_ne_zero K hnu z₀
    (SourceCanonicalHolonomyReadback.sourceBasepoint m)
  have hcart : cartan ∈ (T false).ker :=
    (Task0608KernelClasses.partial_kernel_iff_zero_graph _ _).mpr
      (normalized_cartan_in_kernel m hm n hnu z₀ lambda)
  obtain ⟨⟨hRfd, hRdim⟩, ⟨hCfd, hCdim⟩⟩ :=
    end_kernel_dimensions m hm n hnu hlarge z₀ lambda hlo
  refine ⟨hne, ?_, ?_⟩
  · letI := hRfd
    let h : (T false).ker := ⟨cartan, hcart⟩
    have hh : h ≠ 0 := fun hz => hne (congrArg Subtype.val hz)
    intro u
    constructor
    · intro hu
      let v : (T false).ker := ⟨u, (Task0608KernelClasses.partial_kernel_iff_zero_graph _ _).mpr hu⟩
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' h hh).mp hRdim v
      exact ⟨c, (congrArg Subtype.val hc).symm⟩
    · rintro ⟨c, rfl⟩
      exact (Task0608KernelClasses.partial_kernel_iff_zero_graph _ _).mp
        ((T false).ker.smul_mem c hcart)
  · letI := hCfd
    haveI : Subsingleton (T true).ker := (Module.finrank_zero_iff.mp hCdim)
    intro u
    constructor
    · intro hu
      let v : (T true).ker := ⟨u, (Task0608KernelClasses.partial_kernel_iff_zero_graph _ _).mpr hu⟩
      exact congrArg Subtype.val (Subsingleton.elim v 0)
    · intro hu
      subst u
      exact (T true).graph.zero_mem

run_cmd Lean.logInfo "AGY18:ACTUAL_KERNEL_VALUES_END_NOT_PASS"
end CartanDetails
open CartanDetails

/- The fixed parent's spatial inverse is private. Reuse its elementary
closed-range/orthogonal-complement argument in this owned module, without
rebuilding or changing any parent. -/
run_cmd Lean.logInfo "AGY18:SPATIAL_RESOLVENT_BEGIN_NOT_PASS"
theorem spatial_inverse_of_shifted_bound :
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : LinearPMap (RingHom.id ℝ) (H) (H))
    (hAdj : T.adjoint = T) (shift delta : ℝ) (hdelta : 0 < delta)
    (hgap : ∀ u : T.domain, delta * ‖(u : H)‖ ≤ ‖T u + shift • (u : H)‖),
    ∃ (B : H →L[ℝ] H)
      (hBdom : ∀ f : H, B f ∈ T.domain),
      (∀ f : H,
        T ⟨B f, hBdom f⟩ + shift • B f = f) ∧
      (∀ u : T.domain,
        B (T u + shift • (u : H)) = (u : H)) ∧
      ‖B‖ ≤ delta⁻¹ ∧
      ∀ f g : H, ⟪B f, g⟫_ℝ = ⟪f, B g⟫_ℝ := by
  intro H _instNormedH _instInnerH _instCompleteH T hAdj shift delta hdelta hgap
  classical
  have hSA : IsSelfAdjoint T := LinearPMap.isSelfAdjoint_def.mpr hAdj
  have hDense : Dense (T.domain : Set H) := hSA.dense_domain
  have hTClosed : IsClosed (T.graph : Set (H × H)) := hSA.isClosed
  let L : H →ₗ[ℝ] H := shift • LinearMap.id
  let S : LinearPMap (RingHom.id ℝ) H H := L +ᵥ T
  have hSdomain : S.domain = T.domain := LinearPMap.vadd_domain L T
  have hSapply (u : T.domain) : S u = shift • (u : H) + T u := by
    change (L +ᵥ T) u = shift • (u : H) + T u
    rw [LinearPMap.vadd_apply]
    rfl
  let shear : (H × H) →L[ℝ] (H × H) :=
    (ContinuousLinearMap.fst ℝ H H).prod
      ((ContinuousLinearMap.snd ℝ H H) - shift • ContinuousLinearMap.fst ℝ H H)
  have hSgraph : (S.graph : Set (H × H)) =
      shear ⁻¹' (T.graph : Set (H × H)) := by
    ext p
    change (p ∈ S.graph ↔ (p.1, p.2 - shift • p.1) ∈ T.graph)
    rw [LinearPMap.mem_graph_iff S, LinearPMap.mem_graph_iff T]
    constructor
    · rintro ⟨u, hu, huS⟩
      refine ⟨u, hu, ?_⟩
      rw [← hu, ← huS, hSapply]
      exact (add_sub_cancel_left (shift • (u : H)) (T u)).symm
    · rintro ⟨u, hu, huT⟩
      refine ⟨u, hu, ?_⟩
      rw [hSapply, huT, hu]
      exact (add_sub_assoc' (shift • p.1) p.2 (shift • p.1)).trans
        (add_sub_cancel_left (shift • p.1) p.2)
  have hSClosed : IsClosed (S.graph : Set (H × H)) := by
    rw [hSgraph]
    exact hTClosed.preimage shear.continuous
  let G : ClosedSubmodule ℝ (H × H) := ⟨S.graph, hSClosed⟩
  letI : CompleteSpace G := inferInstance
  let out : G →L[ℝ] H :=
    (ContinuousLinearMap.snd ℝ H H).comp G.toSubmodule.subtypeL
  let value : G →L[ℝ] H :=
    (ContinuousLinearMap.fst ℝ H H).comp G.toSubmodule.subtypeL
  have hNorm (g : G) : ‖g‖ = max ‖value g‖ ‖out g‖ := rfl
  have hGraph (g : G) : ∃ u : T.domain,
      (u : H) = value g ∧ T u + shift • (u : H) = out g := by
    obtain ⟨u, hu, huS⟩ := (LinearPMap.mem_graph_iff S).mp g.property
    refine ⟨u, hu, ?_⟩
    calc
      T u + shift • (u : H) = shift • (u : H) + T u := add_comm _ _
      _ = S u := (hSapply u).symm
      _ = out g := huS
  have hDivide (a b : ℝ) (hab : delta * a ≤ b) : a ≤ delta⁻¹ * b := by
    calc
      a = delta⁻¹ * (delta * a) := by
        rw [← mul_assoc, inv_mul_cancel₀ hdelta.ne', one_mul]
      _ ≤ delta⁻¹ * b := mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hdelta.le)
  have hValueBound (g : G) : ‖value g‖ ≤ delta⁻¹ * ‖out g‖ := by
    apply hDivide
    obtain ⟨u, hu, huS⟩ := hGraph g
    calc
      delta * ‖value g‖ = delta * ‖(u : H)‖ := by rw [← hu]
      _ ≤ ‖T u + shift • (u : H)‖ := hgap u
      _ = ‖out g‖ := by rw [huS]
  let K : _root_.NNReal := ⟨max delta⁻¹ 1, le_trans zero_le_one (le_max_right _ _)⟩
  have hGraphBound (g : G) : ‖g‖ ≤ (K : ℝ) * ‖out g‖ := by
    rw [hNorm]
    change max ‖value g‖ ‖out g‖ ≤ max delta⁻¹ 1 * ‖out g‖
    apply max_le
    · exact (hValueBound g).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (le_max_right delta⁻¹ 1) (norm_nonneg (out g))
  have hAnti : AntilipschitzWith K out :=
    AntilipschitzWith.of_le_mul_dist fun g h => by
      rw [_root_.dist_eq_norm g h, _root_.dist_eq_norm (out g) (out h)]
      simpa only [map_sub] using hGraphBound (g - h)
  have hOutClosed : IsClosed (Set.range out) := hAnti.isClosed_range out.uniformContinuous
  have hRangeClosed : IsClosed (out.range : Set H) := hOutClosed
  let M : ClosedSubmodule ℝ H := ⟨out.range, hRangeClosed⟩
  have hPerpZero (z : H)
      (hz : ∀ u : T.domain, ⟪z, T u + shift • (u : H)⟫_ℝ = 0) : z = 0 := by
    have hRep : ∀ u : T.domain, ⟪(-shift) • z, (u : H)⟫_ℝ = ⟪z, T u⟫_ℝ := by
      intro u
      have hh : ⟪z, T u⟫_ℝ + shift * ⟪z, (u : H)⟫_ℝ = 0 := by
        have hzu := hz u
        rw [_root_.inner_add_right (𝕜 := ℝ) z (T u) (shift • (u : H)),
          _root_.real_inner_smul_right z (u : H) shift] at hzu
        exact hzu
      rw [real_inner_smul_left]
      linarith
    have hzAdj : z ∈ T.adjoint.domain :=
      LinearPMap.mem_adjoint_domain_of_exists (T := T) z ⟨(-shift) • z, hRep⟩
    have hzValue : T.adjoint ⟨z, hzAdj⟩ = (-shift) • z :=
      LinearPMap.adjoint_apply_eq (T := T) hDense ⟨z, hzAdj⟩ hRep
    have hzT : z ∈ T.domain := by simpa only [hAdj] using hzAdj
    have hTz : T ⟨z, hzT⟩ = (-shift) • z := by
      have hzGraph : (z, (-shift) • z) ∈ T.graph := by
        rw [← hAdj]
        exact (LinearPMap.mem_graph_iff T.adjoint).mpr
          ⟨⟨z, hzAdj⟩, rfl, hzValue⟩
      exact LinearPMap.mem_graph_snd_inj T
        (LinearPMap.mem_graph T ⟨z, hzT⟩) hzGraph rfl
    have hzero : delta * ‖z‖ ≤ 0 := by
      have hh := hgap ⟨z, hzT⟩
      simpa only [hTz, neg_smul, neg_add_cancel, norm_zero] using hh
    have hn : ‖z‖ = 0 := by
      apply le_antisymm ?_ (norm_nonneg z)
      simpa only [mul_zero] using hDivide ‖z‖ 0 hzero
    exact norm_eq_zero.mp hn
  have hSurj : Function.Surjective out := by
    intro f
    let p : H := M.toSubmodule.starProjection f
    let z : H := f - p
    have hz : z = 0 := by
      apply hPerpZero
      intro u
      let gu : G := ⟨((u : H), S u), LinearPMap.mem_graph S u⟩
      have huM : T u + shift • (u : H) ∈ M.toSubmodule := by
        change T u + shift • (u : H) ∈ out.range
        refine ⟨gu, ?_⟩
        change S u = T u + shift • (u : H)
        rw [hSapply]
        exact add_comm _ _
      change ⟪f - M.toSubmodule.starProjection f, T u + shift • (u : H)⟫_ℝ = 0
      exact M.toSubmodule.starProjection_inner_eq_zero f (T u + shift • (u : H)) huM
    have hp : p ∈ M.toSubmodule := M.toSubmodule.starProjection_apply_mem f
    have hfp : f = p := sub_eq_zero.mp hz
    have hf : f ∈ out.range := by rw [hfp]; exact hp
    exact hf
  have hKer : out.ker = ⊥ := LinearMap.ker_eq_bot.mpr hAnti.injective
  have hRange : out.range = ⊤ := LinearMap.range_eq_top.mpr hSurj
  let e : G ≃L[ℝ] H := ContinuousLinearEquiv.ofBijective out hKer hRange
  let B : H →L[ℝ] H := value.comp e.symm.toContinuousLinearMap
  have hBGraph (f : H) : ∃ u : T.domain,
      (u : H) = B f ∧ T u + shift • (u : H) = f := by
    obtain ⟨u, hu, huS⟩ := hGraph (e.symm f)
    refine ⟨u, hu, ?_⟩
    exact huS.trans (ContinuousLinearEquiv.ofBijective_apply_symm_apply out hKer hRange f)
  have hBdom : ∀ f : H, B f ∈ T.domain := by
    intro f
    obtain ⟨u, hu, _⟩ := hBGraph f
    rw [← hu]
    exact u.property
  have hBright : ∀ f : H, T ⟨B f, hBdom f⟩ + shift • B f = f := by
    intro f
    obtain ⟨u, hu, huS⟩ := hBGraph f
    have hsub : (⟨B f, hBdom f⟩ : T.domain) = u := Subtype.ext hu.symm
    calc
      T ⟨B f, hBdom f⟩ + shift • B f = T u + shift • (u : H) := by rw [hsub, ← hu]
      _ = f := huS
  have hBleft : ∀ u : T.domain, B (T u + shift • (u : H)) = (u : H) := by
    intro u
    let gu : G := ⟨((u : H), S u), LinearPMap.mem_graph S u⟩
    have hgu : out gu = T u + shift • (u : H) := by
      change S u = T u + shift • (u : H)
      rw [hSapply]
      exact add_comm _ _
    change value (e.symm (T u + shift • (u : H))) = (u : H)
    rw [← hgu]
    exact congrArg value (ContinuousLinearEquiv.ofBijective_symm_apply_apply out hKer hRange gu)
  have hBpoint (f : H) : ‖B f‖ ≤ delta⁻¹ * ‖f‖ := by
    apply hDivide
    have hh := hgap ⟨B f, hBdom f⟩
    simpa only [hBright f] using hh
  have hBnorm : ‖B‖ ≤ delta⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound B (inv_nonneg.mpr hdelta.le) hBpoint
  have hFormal : T.IsFormalAdjoint T := by
    have hh : T.adjoint.IsFormalAdjoint T := LinearPMap.adjoint_isFormalAdjoint (T := T) hDense
    simpa only [hAdj] using hh
  have hBsym : ∀ f g : H, ⟪B f, g⟫_ℝ = ⟪f, B g⟫_ℝ := by
    intro f g
    have hform := hFormal ⟨B f, hBdom f⟩ ⟨B g, hBdom g⟩
    calc
      ⟪B f, g⟫_ℝ = ⟪B f, T ⟨B g, hBdom g⟩ + shift • B g⟫_ℝ := by rw [hBright g]
      _ = ⟪B f, T ⟨B g, hBdom g⟩⟫_ℝ + shift * ⟪B f, B g⟫_ℝ := by
        rw [inner_add_right, inner_smul_right]
      _ = ⟪T ⟨B f, hBdom f⟩, B g⟫_ℝ + shift * ⟪B f, B g⟫_ℝ := by rw [← hform]
      _ = ⟪T ⟨B f, hBdom f⟩ + shift • B f, B g⟫_ℝ := by
        rw [inner_add_left, real_inner_smul_left]
      _ = ⟪f, B g⟫_ℝ := by rw [hBright f]
  exact ⟨B, hBdom, hBright, hBleft, hBnorm, hBsym⟩

run_cmd Lean.logInfo "AGY18:SPATIAL_INVERSE_END_NOT_PASS"

/-- A real resolvent in the entire interval allowed by the shifted bound. -/
theorem real_resolvent_from_shifted_bound
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →ₗ.[ℝ] E) (hAdj : T.adjoint = T) (shift kap : ℝ) (hkap : 0 < kap)
    (hgap : ∀ v : T.domain, kap * ‖(v : E)‖ ≤ ‖T v + shift • (v : E)‖)
    (a : ℝ) (ha : |a| < kap) :
    ∃ Q : E →L[ℝ] E, ‖Q‖ ≤ (kap - |a|)⁻¹ ∧
      (∀ f : E, (Q f, f + (a - shift) • Q f) ∈ T.graph) ∧
      (∀ u v : E, (u,v) ∈ T.graph → Q (v + (shift - a) • u) = u) := by
  have hpos : 0 < kap - |a| := sub_pos.mpr ha
  have hsmall (u : T.domain) :
      (kap - |a|) * ‖(u : E)‖ ≤ ‖T u + (shift - a) • (u : E)‖ := by
    have hid : T u + shift • (u : E) =
        (T u + (shift - a) • (u : E)) + a • (u : E) := by
      rw [sub_smul]
      abel
    have hb := norm_add_le (T u + (shift - a) • (u : E)) (a • (u : E))
    rw [← hid, norm_smul, Real.norm_eq_abs] at hb
    nlinarith only [hgap u, hb]
  obtain ⟨Q, hdom, hright, hleft, hnorm, _⟩ :=
    spatial_inverse_of_shifted_bound E T hAdj (shift - a) (kap - |a|) hpos hsmall
  refine ⟨Q, hnorm, ?_, ?_⟩
  · intro f
    apply T.mem_graph_iff.mpr
    refine ⟨⟨Q f, hdom f⟩, rfl, ?_⟩
    have he := hright f
    calc
      T ⟨Q f, hdom f⟩ = f - (shift - a) • Q f := eq_sub_of_add_eq he
      _ = f + (a - shift) • Q f := by
        rw [sub_smul, sub_smul]
        abel
  · intro u v huv
    obtain ⟨w, hw, hTw⟩ := T.mem_graph_iff.mp huv
    have he := hleft w
    rw [hw, hTw] at he
    exact he


private def recordShift (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  IO.FS.withFile "AGY18_BOUNDARIES.log" .append fun out => do
    out.putStrLn s!"{stamp}: {stage}: NOT_PASS"
    out.flush
run_cmd recordShift "ACTUAL_SHIFTED_BOUNDS_BEGIN"
set_option maxHeartbeats 200000

def EndSlotBounds (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →ₗ.[ℝ] E) (shift kap : ℝ) : Prop :=
  0 < kap ∧
    (∀ v : T.domain, kap * ‖(v : E)‖ ≤ ‖T v + shift • (v : E)‖) ∧
    (∀ a : ℝ, |a| < kap → ∃ Q : E →L[ℝ] E,
      ‖Q‖ ≤ (kap - |a|)⁻¹ ∧
      (∀ f : E, (Q f, f + (a - shift) • Q f) ∈ T.graph) ∧
      (∀ u v : E, (u,v) ∈ T.graph → Q (v + (shift - a) • u) = u))

/-- The original R shift is negative; the original C shift is exactly zero. -/
theorem actual_shifted_lower_bounds
    (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hnu : 0 < (n : ℝ))
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (z₀ : Circle) (lambda : birthTargetResidueInterval m)
    (hlo : birthTargetLowerResidue m < lambda.val) :
    let K := sourceRepresentative m
    let E := H K (n : ℝ)
    let T := fun s => minimalHessian K hnu z₀ (endConnection m hm lambda s).form
      (endConnection m hm lambda s).mem_su2 (endConnection m hm lambda s).smooth
    ∃ eta : ℝ, 0 < eta ∧ ∀ delta : ℝ, 0 < delta → delta < eta / 2 →
      let shift := fun s : Bool => if s then (0 : ℝ) else -delta
      let kap := fun s : Bool => if s then eta else delta
      ∀ s : Bool, EndSlotBounds E (T s) (shift s) (kap s) := by
  dsimp only
  run_tac (liftM (recordShift "SHIFT_ENTERED_BODY") : Lean.Elab.Tactic.TacticM Unit)
  let K : Representative := sourceRepresentative m
  let E : Type := H K (n : ℝ)
  letI : NormedAddCommGroup E := inferInstance
  letI : InnerProductSpace ℝ E := inferInstance
  letI : CompleteSpace E := inferInstance
  let T : Bool → (E →ₗ.[ℝ] E) := fun s => minimalHessian K hnu z₀ (endConnection m hm lambda s).form
    (endConnection m hm lambda s).mem_su2 (endConnection m hm lambda s).smooth
  obtain ⟨eta, heta, hgap⟩ := common_positive_gap m hm n hnu hlarge z₀ lambda
  have hk := (end_kernel_values m hm n hnu hlarge z₀ lambda hlo).2.2
  run_tac (liftM (recordShift "SHIFT_PARENT_GAP_AND_KERNEL") : Lean.Elab.Tactic.TacticM Unit)
  refine ⟨eta, heta, ?_⟩
  intro delta hdelta hsmall
  let shift := fun s : Bool => if s then (0 : ℝ) else -delta
  let kap := fun s : Bool => if s then eta else delta
  have hkap (s : Bool) : 0 < kap s := by cases s <;> assumption
  run_tac (liftM (recordShift "SHIFT_KAP_POS") : Lean.Elab.Tactic.TacticM Unit)
  have hb (s : Bool) (u : (T s).domain) :
      kap s * ‖(u : E)‖ ≤ ‖T s u + shift s • (u : E)‖ := by
    cases s with
    | false =>
      run_tac (liftM (recordShift "SHIFT_R_COERCIVITY_BEGIN") : Lean.Elab.Tactic.TacticM Unit)
      exact SourceGenericEndpointShiftCoercivity.endpoint_shift_coercivity E (T false)
        (end_maximal_domain m hm n hnu hlarge z₀ lambda false).1
        eta heta (hgap false) delta hdelta hsmall (-delta) (Or.inr rfl) u
    | true =>
      run_tac (liftM (recordShift "SHIFT_C_COERCIVITY_BEGIN") : Lean.Elab.Tactic.TacticM Unit)
      have horth : ∀ v : (T true).domain, T true v = 0 → inner ℝ (u : E) (v : E) = 0 := by
        intro v hv
        have hg : ((v : E), (0 : E)) ∈ (T true).graph := by
          simpa only [hv] using (T true).mem_graph v
        have hz : (v : E) = 0 := (hk (v : E)).mp hg
        rw [hz, inner_zero_right]
      have h := hgap true u horth
      change eta * ‖(u : E)‖ ≤ ‖T true u + (0 : ℝ) • (u : E)‖
      simpa only [zero_smul, add_zero] using h
  intro s
  run_tac (liftM (recordShift "SHIFT_BOUNDS_DONE") : Lean.Elab.Tactic.TacticM Unit)
  refine ⟨hkap s, hb s, ?_⟩
  intro a ha
  exact real_resolvent_from_shifted_bound E (T s)
    (end_adjoint_and_compact m hm n hnu hlarge z₀ lambda s).1
    (shift s) (kap s) (hkap s) (hb s) a ha

run_cmd recordShift "ACTUAL_SHIFTED_BOUNDS_END"
set_option maxHeartbeats 300000

run_cmd recordShift "ACTUAL_TIME_INVERSE_BEGIN"

theorem actual_rc_constant_time_inverse
    (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hnu : 0 < (n : ℝ))
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (z₀ : Circle) (lambda : birthTargetResidueInterval m)
    (hlo : birthTargetLowerResidue m < lambda.val) :
    let K := sourceRepresentative m
    let E := H K (n : ℝ)
    let T := fun s => minimalHessian K hnu z₀ (endConnection m hm lambda s).form
      (endConnection m hm lambda s).mem_su2 (endConnection m hm lambda s).smooth
    ∃ eta : ℝ, 0 < eta ∧ ∀ delta : ℝ, 0 < delta → delta < eta / 2 →
      ∀ sig : Bool → ℝ, (∀ s, sig s = 1 ∨ sig s = -1) →
      ∀ s : Bool,
        EndSlotBounds E (T s) (if s then (0 : ℝ) else -delta) (if s then eta else delta) ∧
        ConstantEndInverse E (T s) (sig s)
          (if s then (0 : ℝ) else -delta) (if s then eta else delta) := by
  dsimp only
  obtain ⟨eta, heta, hb⟩ := actual_shifted_lower_bounds m hm n hnu hlarge z₀ lambda hlo
  run_tac (liftM (recordShift "ACTUAL_TIME_BOUND_SUPPLIED") : Lean.Elab.Tactic.TacticM Unit)
  refine ⟨eta, heta, ?_⟩
  intro delta hd hs sig hsig s
  obtain ⟨hkap, hgap, hres⟩ := hb delta hd hs s
  refine ⟨⟨hkap, hgap, hres⟩, ?_⟩
  exact source_constant_end_inverse _ _
    (end_adjoint_and_compact m hm n hnu hlarge z₀ lambda s).1
    (sig s) (if s then (0 : ℝ) else -delta) (if s then eta else delta)
    (hsig s) hkap hgap

run_cmd recordShift "ACTUAL_TIME_INVERSE_END"

run_cmd Lean.logInfo "AGY18:COMPACT_SMOOTHING_BEGIN_NOT_PASS"

theorem time_convolution_uniform_operator_bound
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (rho : ℝ → ℝ) (hr : Continuous rho) (hc : HasCompactSupport rho) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (v : TimeL2 E) (t : ℝ),
      ‖pointConvolution rho v t‖ ≤ B * ‖v‖ := by
  let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  have hm : MemLp rho 2 (volume : Measure ℝ) := hr.memLp_of_hasCompactSupport hc
  let B := ‖L‖ * (eLpNorm rho 2 (volume : Measure ℝ)).toReal
  refine ⟨B, mul_nonneg L.opNorm_nonneg ENNReal.toReal_nonneg, ?_⟩
  intro v t
  have hn : ‖L‖ₑ * eLpNorm rho 2 volume * eLpNorm (v : ℝ → E) 2 volume ≠ (∞ : ℝ≥0∞) := by
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by finiteness) hm.eLpNorm_lt_top.ne) (Lp.eLpNorm_ne_top v)
  have hb := enorm_convolution_le (L := L) (p := 2) (q := 2)
    hm.aestronglyMeasurable (Lp.aestronglyMeasurable v) t
  have hb' := ENNReal.toReal_mono hn hb
  simpa only [pointConvolution_eq_convolution, toReal_enorm,
    ENNReal.toReal_mul, ← Lp.norm_def, B, mul_assoc] using hb'

theorem closed_submodule_integral_mem
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (G : ClosedSubmodule ℝ F) (f : ℝ → F) (hf : Integrable f)
    (hg : ∀ᵐ r : ℝ ∂(volume : Measure ℝ), f r ∈ G) : (∫ r : ℝ, f r) ∈ G := by
  letI : IsClosed (G.toSubmodule : Set F) := G.isClosed
  let Q : F →L[ℝ] F ⧸ G.toSubmodule := G.toSubmodule.mkQL
  have he : Q (∫ r : ℝ, f r) = 0 := by
    calc
      Q (∫ r : ℝ, f r) = ∫ r : ℝ, Q (f r) := (Q.integral_comp_comm hf).symm
      _ = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hg] with r hr
        change G.toSubmodule.mkQ (f r) = 0
        exact (Submodule.Quotient.mk_eq_zero G.toSubmodule).mpr hr
  have hm : (∫ r : ℝ, f r) ∈ G.toSubmodule.mkQ.ker := he
  have hh : (∫ r : ℝ, f r) ∈ G.toSubmodule := by
    simpa only [Submodule.ker_mkQ] using hm
  exact hh

run_cmd Lean.logInfo "AGY18:COMPACT_SMOOTHING_BASE_END_NOT_PASS"

theorem convolution_preserves_closed_graph
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (G : ClosedSubmodule ℝ (E × E))
    (rho : ℝ → ℝ) (hr : Continuous rho) (hc : HasCompactSupport rho)
    (u a : TimeL2 E) (hg : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), (u t,a t) ∈ G)
    (t : ℝ) : (pointConvolution rho u t, pointConvolution rho a t) ∈ G := by
  have hiu := pointConvolution_integrable_kernel rho hr hc u t
  have hia := pointConvolution_integrable_kernel rho hr hc a t
  have him := hiu.prodMk hia
  have hg' := ((volume : Measure ℝ).measurePreserving_sub_left t).quasiMeasurePreserving.ae hg
  have hh := closed_submodule_integral_mem (E × E) G
    (fun s : ℝ => (rho s • u (t-s), rho s • a (t-s))) him (by
      filter_upwards [hg'] with s hs
      exact G.smul_mem (rho s) hs)
  rw [integral_pair hiu hia] at hh
  exact hh

run_cmd Lean.logInfo "AGY18:CONVOLUTION_GRAPH_END_NOT_PASS"

theorem convolution_values_in_common_compact_set
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (G : ClosedSubmodule ℝ (E × E))
    (hG : IsCompactOperator ((ContinuousLinearMap.fst ℝ E E).comp G.toSubmodule.subtypeL))
    (X : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E × TimeL2 E))
    (hx : ∀ v : X, ∀ᵐ t : ℝ ∂(volume : Measure ℝ), (v.val.1 t,v.val.2.2 t) ∈ G)
    (rho : ℝ → ℝ) (hr : Continuous rho) (hc : HasCompactSupport rho) :
    ∃ K : Set E, IsCompact K ∧ ∀ v : X, ‖v‖ ≤ 1 → ∀ t : ℝ,
      pointConvolution rho v.val.1 t ∈ K := by
  obtain ⟨B,hB,hbound⟩ := time_convolution_uniform_operator_bound E rho hr hc
  obtain ⟨K,hK,hinc⟩ := hG.image_closedBall_subset_compact B
  refine ⟨K,hK,?_⟩
  intro v hv t
  let q : G := ⟨(pointConvolution rho v.val.1 t, pointConvolution rho v.val.2.2 t),
    convolution_preserves_closed_graph E G rho hr hc _ _ (hx v) t⟩
  apply hinc
  refine ⟨q,?_,rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  change max ‖pointConvolution rho v.val.1 t‖ ‖pointConvolution rho v.val.2.2 t‖ ≤ B
  apply max_le
  · exact (hbound _ t).trans (by
      have hu : ‖v.val.1‖ ≤ 1 := (norm_fst_le v.val).trans hv
      nlinarith)
  · exact (hbound _ t).trans (by
      have ha : ‖v.val.2.2‖ ≤ 1 := (norm_snd_le v.val.2).trans ((norm_snd_le v.val).trans hv)
      nlinarith)

run_cmd Lean.logInfo "AGY18:COMPACT_VALUES_END_NOT_PASS"

run_cmd recordShift "AFTER_COMPACT_SMOOTHING_HELPER"

run_cmd Lean.logInfo "AGY18:TIME_MULTIPLIERS_BEGIN_NOT_PASS"

/-- Actual bounded multiplication on the unchanged real time L2. -/
theorem scalar_time_multiplier
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (chi : ℝ → ℝ) (hchi : Measurable chi) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ r, |chi r| ≤ M) :
    ∃ R : TimeL2 E →L[ℝ] TimeL2 E, ‖R‖ ≤ M ∧
      ∀ u : TimeL2 E, (fun r => R u r) =ᵐ[volume] fun r => chi r • u r := by
  have hm (u : TimeL2 E) : MemLp (fun r => chi r • u r) 2 (volume : Measure ℝ) :=
    (Lp.memLp u).of_le_mul
      (hchi.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))
      (Eventually.of_forall fun r => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hb r) (norm_nonneg _))
  let m : TimeL2 E → TimeL2 E := fun u => (hm u).toLp _
  have hv (u : TimeL2 E) : (fun r => m u r) =ᵐ[volume] fun r => chi r • u r :=
    (hm u).coeFn_toLp
  let q : TimeL2 E →ₗ[ℝ] TimeL2 E := {
    toFun := m
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [hv (u + v), hv u, hv v, Lp.coeFn_add u v,
        Lp.coeFn_add (m u) (m v)] with r h1 h2 h3 h4 h5
      change m (u + v) r = (m u + m v) r
      simp only [Pi.add_apply] at h4 h5
      rw [h1, h5, h4, smul_add, h2, h3]
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [hv (c • u), hv u, Lp.coeFn_smul c u,
        Lp.coeFn_smul c (m u)] with r h1 h2 h3 h4
      change m (c • u) r = (c • m u) r
      simp only [Pi.smul_apply] at h3 h4
      rw [h1, h4, h3, h2, smul_smul, smul_smul, mul_comm (chi r) c] }
  have hnorm (u : TimeL2 E) : ‖q u‖ ≤ M * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hv u] with r hr
    rw [show q u r = m u r from rfl, hr, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb r) (norm_nonneg _)
  exact ⟨q.mkContinuous M hnorm, q.mkContinuous_norm_le hM hnorm, hv⟩

run_cmd Lean.logInfo "AGY18:TIME_MULTIPLIERS_END_NOT_PASS"

theorem compact_scalar_pairing_integrable
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : TimeL2 E) (g : ℝ → ℝ) (hg : Continuous g) (hc : HasCompactSupport g) (x : E) :
    Integrable (fun r => g r * inner ℝ (u r) x) := by
  have hi : Integrable (fun r => g r • u r) :=
    ((Lp.memLp u).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable_smul_left_of_hasCompactSupport hg hc
  have hint := (innerSL ℝ x).integrable_comp hi
  change Integrable (fun r => inner ℝ x (g r • u r)) at hint
  simpa only [real_inner_smul_right, real_inner_comm] using hint

/-- The genuine compact scalar tests give the cutoff weak derivative, including
the derivative term with its actual sign. -/
theorem weak_time_cutoff_product
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (chi : ℝ → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (u du v dv : TimeL2 E)
    (hu : Task0606GenericRegularity.WeakTimeDerivative E u du)
    (hv : (fun r => v r) =ᵐ[volume] fun r => chi r • u r)
    (hdv : (fun r => dv r) =ᵐ[volume] fun r => chi r • du r + deriv chi r • u r) :
    Task0606GenericRegularity.WeakTimeDerivative E v dv := by
  intro phi hc x
  let g : ℝ → ℝ := fun r => chi r * phi r
  have hg : ContDiff ℝ ∞ g := hchi.mul (phi.smooth ⊤)
  have hgc : HasCompactSupport g := hc.mul_left
  let psi := hgc.toSchwartzMap hg
  have hweak := hu psi (by exact hgc) x
  change (∫ r, deriv g r * inner ℝ (u r) x) = -(∫ r, g r * inner ℝ (du r) x) at hweak
  have hd (r : ℝ) : deriv g r = deriv chi r * phi r + chi r * deriv (phi : ℝ → ℝ) r := by
    exact (hchi.differentiable (by simp) r).hasDerivAt.mul (phi.hasDerivAt r) |>.deriv
  have hterm1 : Integrable (fun r => (deriv chi r * phi r) * inner ℝ (u r) x) :=
    compact_scalar_pairing_integrable E u _
      ((hchi.continuous_deriv (by simp)).mul phi.continuous) hc.mul_left x
  have hterm2 : Integrable (fun r => (chi r * deriv (phi : ℝ → ℝ) r) * inner ℝ (u r) x) :=
    compact_scalar_pairing_integrable E u _
      (hchi.continuous.mul (SchwartzMap.derivCLM ℝ ℝ phi).continuous) hc.deriv.mul_left x
  have heq : (fun r => deriv g r * inner ℝ (u r) x) =
      (fun r => (deriv chi r * phi r) * inner ℝ (u r) x) +
      (fun r => (chi r * deriv (phi : ℝ → ℝ) r) * inner ℝ (u r) x) := by
    funext r
    rw [hd, add_mul]
    rfl
  rw [heq] at hweak
  change (∫ r, (deriv chi r * phi r) * inner ℝ (u r) x +
    (chi r * deriv (phi : ℝ → ℝ) r) * inner ℝ (u r) x) = _ at hweak
  rw [integral_add hterm1 hterm2] at hweak
  have h1 : (∫ r, deriv (phi : ℝ → ℝ) r * inner ℝ (v r) x) =
      ∫ r, (chi r * deriv (phi : ℝ → ℝ) r) * inner ℝ (u r) x := by
    apply integral_congr_ae
    filter_upwards [hv] with r hr
    rw [hr, real_inner_smul_left]
    ring
  have h2 : (∫ r, phi r * inner ℝ (dv r) x) =
      (∫ r, g r * inner ℝ (du r) x) +
      ∫ r, (deriv chi r * phi r) * inner ℝ (u r) x := by
    have hcdu := compact_scalar_pairing_integrable E du g hg.continuous hgc x
    rw [← integral_add hcdu hterm1]
    apply integral_congr_ae
    filter_upwards [hdv] with r hr
    rw [hr, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    dsimp only [g, Pi.add_apply]
    ring
  rw [h1, h2]
  linarith only [hweak]

run_cmd Lean.logInfo "AGY18:CUTOFF_JET_MAPS_BEGIN_NOT_PASS"

theorem cutoff_jet_maps_and_exact_commutator
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →ₗ.[ℝ] E) (sig shift : ℝ)
    (X : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E × TimeL2 E))
    (hX : ∀ v : TimeL2 E × TimeL2 E × TimeL2 E, v ∈ X.toSubmodule ↔
      Task0606GenericRegularity.WeakTimeDerivative E v.1 v.2.1 ∧
      ∀ᵐ r : ℝ ∂(volume : Measure ℝ), (v.1 r,v.2.2 r) ∈ T.graph)
    (P : X →L[ℝ] TimeL2 E)
    (hP : ∀ v : X, P v = sig • v.val.2.1 + v.val.2.2 + shift • v.val.1)
    (chi : ℝ → ℝ) (hchi : ContDiff ℝ ∞ chi) (hb : ∀ r, |chi r| ≤ 1)
    (hc : HasCompactSupport (deriv chi)) :
    ∃ (Xchi : X →L[ℝ] X) (Mchi : TimeL2 E →L[ℝ] TimeL2 E) (Cchi : X →L[ℝ] TimeL2 E),
      (∀ f, (fun r => Mchi f r) =ᵐ[volume] fun r => chi r • f r) ∧
      (∀ v : X, let u := v.val; let w := (Xchi v).val
        (fun r => w.1 r) =ᵐ[volume] (fun r => chi r • u.1 r) ∧
        (fun r => w.2.1 r) =ᵐ[volume]
          (fun r => chi r • u.2.1 r + deriv chi r • u.1 r) ∧
        (fun r => w.2.2 r) =ᵐ[volume] (fun r => chi r • u.2.2 r)) ∧
      (∀ v : X, (fun r => Cchi v r) =ᵐ[volume] fun r => (sig * deriv chi r) • v.val.1 r) ∧
      P.comp Xchi = Mchi.comp P + Cchi := by
  classical
  let L := TimeL2 E
  let V := L × L × L
  obtain ⟨Mchi, _hMn, hM⟩ := scalar_time_multiplier E chi hchi.continuous.measurable 1 zero_le_one hb
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous (hchi.continuous_deriv (by simp))
  obtain ⟨Mdchi, _hDn, hD⟩ := scalar_time_multiplier E (deriv chi)
    (hchi.continuous_deriv (by simp)).measurable (max B 0) (le_max_right _ _)
    (fun r => by
      have hh : |deriv chi r| ≤ B := by simpa only [Real.norm_eq_abs] using hB r
      exact hh.trans (le_max_left B 0))
  let value : X →L[ℝ] L := (ContinuousLinearMap.fst ℝ L (L × L)).comp X.toSubmodule.subtypeL
  let dt : X →L[ℝ] L := ((ContinuousLinearMap.fst ℝ L L).comp
    (ContinuousLinearMap.snd ℝ L (L × L))).comp X.toSubmodule.subtypeL
  let sp : X →L[ℝ] L := ((ContinuousLinearMap.snd ℝ L L).comp
    (ContinuousLinearMap.snd ℝ L (L × L))).comp X.toSubmodule.subtypeL
  let W : X →L[ℝ] V := (Mchi.comp value).prod
    ((Mchi.comp dt + Mdchi.comp value).prod (Mchi.comp sp))
  have hjet (v : X) :
      (fun r => (W v).1 r) =ᵐ[volume] (fun r => chi r • v.val.1 r) ∧
      (fun r => (W v).2.1 r) =ᵐ[volume]
        (fun r => chi r • v.val.2.1 r + deriv chi r • v.val.1 r) ∧
      (fun r => (W v).2.2 r) =ᵐ[volume] (fun r => chi r • v.val.2.2 r) := by
    refine ⟨hM v.val.1, ?_, hM v.val.2.2⟩
    filter_upwards [hM v.val.2.1, hD v.val.1,
      Lp.coeFn_add (Mchi v.val.2.1) (Mdchi v.val.1)] with r hm hd ha
    change (Mchi v.val.2.1 + Mdchi v.val.1) r = _
    exact ha.trans (congrArg₂ (· + ·) hm hd)
  have hmem (v : X) : W v ∈ X.toSubmodule := by
    apply (hX _).mpr
    have hparts := (hX v.val).mp v.property
    refine ⟨weak_time_cutoff_product E chi hchi _ _ _ _ hparts.1
      (hjet v).1 (hjet v).2.1, ?_⟩
    filter_upwards [hparts.2, (hjet v).1, (hjet v).2.2] with r hr hu ha
    rw [hu, ha]
    exact T.graph.smul_mem (chi r) hr
  let Xchi : X →L[ℝ] X := W.codRestrict X.toSubmodule hmem
  let Cchi : X →L[ℝ] L := sig • Mdchi.comp value
  refine ⟨Xchi, Mchi, Cchi, hM, hjet, ?_, ?_⟩
  · intro v
    filter_upwards [hD v.val.1, Lp.coeFn_smul sig (Mdchi v.val.1)] with r hd hs
    change (sig • Mdchi v.val.1) r = _
    rw [hs]
    change sig • Mdchi v.val.1 r = _
    rw [hd, smul_smul]
  · apply ContinuousLinearMap.ext
    intro v
    change P (Xchi v) = Mchi (P v) + sig • Mdchi v.val.1
    rw [hP, hP]
    change sig • (Mchi v.val.2.1 + Mdchi v.val.1) + Mchi v.val.2.2 +
      shift • Mchi v.val.1 = Mchi (sig • v.val.2.1 + v.val.2.2 + shift • v.val.1) +
      sig • Mdchi v.val.1
    rw [map_add, map_add, map_smul, map_smul, smul_add]
    abel

run_cmd Lean.logInfo "AGY18:CUTOFF_JET_MAPS_END_NOT_PASS"

run_cmd recordShift "AFTER_CUTOFF_HELPER"


open scoped Convolution SchwartzMap
open Task0606MollifierFamily

def timeTranslationL (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) : TimeL2 E →L[ℝ] TimeL2 E :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun t : ℝ => t-s)
    (measurePreserving_sub_right volume s)).toContinuousLinearMap

theorem timeTranslationL_apply
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) (v : TimeL2 E) : timeTranslationL E s v = timeTranslate s v := rfl

theorem timeTranslate_add
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (s r : ℝ) (v : TimeL2 E) : timeTranslate s (timeTranslate r v) = timeTranslate (s+r) v := by
  apply Lp.ext
  have hh := (measurePreserving_sub_right (volume : Measure ℝ) s).quasiMeasurePreserving.ae
    (timeTranslate_ae r v)
  filter_upwards [timeTranslate_ae s (timeTranslate r v),hh,timeTranslate_ae (s+r) v] with t hs hr hsr
  change timeTranslate s (timeTranslate r v) t = timeTranslate r v (t-s) at hs
  change timeTranslate r v (t-s) = v (t-s-r) at hr
  change timeTranslate (s+r) v t = v (t-(s+r)) at hsr
  rw [hs,hr,hsr]
  congr 1
  ring

theorem orbit_curve_convolution
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : ℝ → ℝ) (hk : Continuous k) (hc : HasCompactSupport k)
    (u : TimeL2 E) (t : ℝ) :
    (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (fun r : ℝ => timeTranslate (-r) u)) t = timeTranslate (-t) (orbitMean k u) := by
  change (∫ s : ℝ, k s • timeTranslate (-(t-s)) u) = timeTranslationL E (-t) (∫ s : ℝ, k s • timeTranslate s u)
  rw [← (timeTranslationL E (-t)).integral_comp_comm (orbitMean_integrable k hk hc u)]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by
    change k s • timeTranslate (-(t-s)) u = timeTranslationL E (-t) (k s • timeTranslate s u)
    rw [map_smul,timeTranslationL_apply,timeTranslate_add]
    congr 2
    ring

run_cmd Lean.logInfo "AGY18:ORBIT_TRANSLATION_END_NOT_PASS"

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
open Task0606MollifiedGraph
theorem compact_point_convolution_inner
    (kappa : ℝ → ℝ) (hk : Continuous kappa) (hkc : HasCompactSupport kappa)
    (u : TimeL2 E) (t : ℝ) (x : E) :
    ⟪pointConvolution kappa u t, x⟫_ℝ =
      ∫ s : ℝ, kappa (t-s) * ⟪u s, x⟫_ℝ := by
  have hi : ConvolutionExistsAt kappa (u : ℝ → E) t
      (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    hkc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hk
      ((Lp.memLp u).locallyIntegrable (by norm_num)) t
  have hswap : Integrable (fun s : ℝ => kappa (t-s) • u s) :=
    hi.integrable_swap
  calc
    ⟪pointConvolution kappa u t, x⟫_ℝ =
        ⟪(∫ s : ℝ, kappa (t-s) • u s), x⟫_ℝ := by
      rw [pointConvolution_eq_convolution, convolution_lsmul_swap]
    _ = ⟪x, (∫ s : ℝ, kappa (t-s) • u s)⟫_ℝ := real_inner_comm _ _
    _ = ∫ s : ℝ, ⟪x, kappa (t-s) • u s⟫_ℝ :=
      ((innerSL ℝ x).integral_comp_comm hswap).symm
    _ = ∫ s : ℝ, kappa (t-s) * ⟪u s, x⟫_ℝ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun s => by
        change ⟪x, kappa (t-s) • u s⟫_ℝ = kappa (t-s) * ⟪u s, x⟫_ℝ
        rw [real_inner_smul_right, real_inner_comm]

theorem compact_weak_mollified_derivative_eq
    (u du : TimeL2 E)
    (hu : Task0606GenericRegularity.WeakTimeDerivative E u du)
    (n : ℕ) (t : ℝ) :
    pointConvolution (deriv (rho n)) u t = pointConvolution (rho n) du t := by
  have htestSmooth : ContDiff ℝ ∞ (fun s : ℝ => rho n (t-s)) :=
    (rho_contDiff n).comp (contDiff_const.sub contDiff_id)
  have htestCompact : HasCompactSupport (fun s : ℝ => rho n (t-s)) :=
    (rho_hasCompactSupport n).comp_homeomorph (Homeomorph.subLeft t)
  let phi : 𝓢(ℝ, ℝ) := htestCompact.toSchwartzMap htestSmooth
  have hphi : HasCompactSupport (phi : ℝ → ℝ) := htestCompact
  apply ext_inner_right ℝ
  intro x
  have he := hu phi hphi x
  change (∫ s : ℝ, deriv (fun r : ℝ => rho n (t-r)) s * ⟪u s, x⟫_ℝ) =
    -(∫ s : ℝ, rho n (t-s) * ⟪du s, x⟫_ℝ) at he
  simp_rw [deriv_comp_const_sub, neg_mul] at he
  rw [integral_neg] at he
  rw [compact_point_convolution_inner (deriv (rho n)) (rho_deriv_continuous n)
      (rho_deriv_hasCompactSupport n) u t x,
    compact_point_convolution_inner (rho n) (rho_continuous n)
      (rho_hasCompactSupport n) du t x]
  exact neg_injective he

theorem compact_smooth_curve_hasDerivAt
    (u du : TimeL2 E)
    (hu : Task0606GenericRegularity.WeakTimeDerivative E u du)
    (n : ℕ) (t : ℝ) :
    HasDerivAt (pointConvolution (rho n) u) (pointConvolution (rho n) du t) t := by
  rw [← compact_weak_mollified_derivative_eq u du hu n t]
  exact mollified_hasDerivAt u (rho n) (rho_contDiff n) (rho_hasCompactSupport n) t


end

theorem weak_orbit_derivative_eq
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u du : TimeL2 E) (hu : Task0606GenericRegularity.WeakTimeDerivative E u du) (n : ℕ) :
    orbitMean (deriv (rho n)) u = orbitMean (rho n) du := by
  apply Lp.ext
  filter_upwards [orbitMean_ae_pointConvolution (deriv (rho n)) (rho_deriv_continuous n)
    (rho_deriv_hasCompactSupport n) u,
    orbitMean_ae_pointConvolution (rho n) (rho_continuous n) (rho_hasCompactSupport n) du] with t ht hd
  rw [ht,hd,compact_weak_mollified_derivative_eq u du hu n t]

run_cmd Lean.logInfo "AGY18:WEAK_ORBIT_DERIVATIVE_END_NOT_PASS"

theorem weak_time_translation_bound
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u du : TimeL2 E) (hu : Task0606GenericRegularity.WeakTimeDerivative E u du)
    (s : ℝ) : ‖timeTranslate s u - u‖ ≤ |s| * ‖du‖ := by
  have hunit (n : ℕ) : ‖orbitMean (rho n) du‖ ≤ ‖du‖ := by
    have he : (fun r : ℝ => |rho n r|) = rho n := funext fun r => abs_of_nonneg (rho_nonneg n r)
    simpa only [he,rho_integral_one,one_mul] using orbitMean_norm_le (rho n) du
  have hbound (n : ℕ) :
      ‖timeTranslate s (orbitMean (rho n) u) - orbitMean (rho n) u‖ ≤ |s| * ‖du‖ := by
    let L := ContinuousLinearMap.lsmul ℝ ℝ (E := TimeL2 E)
    let f : ℝ → TimeL2 E := (rho n ⋆[L, volume] (fun r : ℝ => timeTranslate (-r) u))
    have hd (t : ℝ) : HasDerivAt f (timeTranslate (-t) (orbitMean (rho n) du)) t := by
      have hg : LocallyIntegrable (fun r : ℝ => timeTranslate (-r) u) :=
        ((timeTranslate_continuous u).comp continuous_neg).locallyIntegrable
      have hh := (rho_hasCompactSupport n).hasDerivAt_convolution_left L
        ((rho_contDiff n).of_le (by simp)) hg t
      rw [orbit_curve_convolution E (deriv (rho n)) (rho_deriv_continuous n)
        (rho_deriv_hasCompactSupport n) u t,weak_orbit_derivative_eq E u du hu n] at hh
      exact hh
    have hh := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := ‖du‖)
      (fun t (_ : t ∈ (Set.univ : Set ℝ)) => (hd t).hasDerivWithinAt)
      (fun t (_ : t ∈ (Set.univ : Set ℝ)) => (by
        rw [timeTranslate_norm]
        exact hunit n)) (Set.mem_univ (0:ℝ)) (Set.mem_univ (-s))
    simpa only [f,L,orbit_curve_convolution E (rho n) (rho_continuous n) (rho_hasCompactSupport n),
      neg_neg,neg_zero,timeTranslate_zero,sub_zero,norm_neg,Real.norm_eq_abs,mul_comm] using hh
  have hl : Tendsto (fun n : ℕ => orbitMean (rho n) u) atTop (𝓝 u) :=
    orbitMean_tendsto rho (Eventually.of_forall rho_nonneg) (Eventually.of_forall rho_integral_one)
      rho_support_tendsto u
  have hs : Tendsto (fun n : ℕ => timeTranslate s (orbitMean (rho n) u)) atTop (𝓝 (timeTranslate s u)) :=
    (timeTranslationL E s).continuous.continuousAt.tendsto.comp hl
  exact le_of_tendsto ((hs.sub hl).norm) (Eventually.of_forall hbound)

run_cmd Lean.logInfo "AGY18:TRANSLATION_BOUND_END_NOT_PASS"

theorem weak_time_mollification_error
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u du : TimeL2 E) (hu : Task0606GenericRegularity.WeakTimeDerivative E u du) (n : ℕ) :
    ‖orbitMean (rho n) u - u‖ ≤ (2 / ((n:ℝ)+1)) * ‖du‖ := by
  let R : ℝ := 2 / ((n:ℝ)+1)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hrint : Integrable (rho n) := (rho_continuous n).integrable_of_hasCompactSupport (rho_hasCompactSupport n)
  have hcint : Integrable (fun s : ℝ => rho n s • u) := hrint.smul_const u
  have heq : orbitMean (rho n) u - u =
      ∫ s : ℝ, rho n s • (timeTranslate s u - u) := by
    simp_rw [smul_sub]
    rw [integral_sub (orbitMean_integrable (rho n) (rho_continuous n) (rho_hasCompactSupport n) u) hcint,
      integral_smul_const,rho_integral_one,one_smul]
    rfl
  rw [heq]
  calc
    ‖∫ s : ℝ, rho n s • (timeTranslate s u - u)‖ ≤ ∫ s : ℝ, rho n s * (R * ‖du‖) := by
      apply MeasureTheory.norm_integral_le_of_norm_le (hrint.mul_const _)
      exact Eventually.of_forall fun s => by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (rho_nonneg n s)]
        by_cases hs : rho n s = 0
        · simp [hs]
        · have hsupp : s ∈ Function.support (rho n) := hs
          rw [rho_support,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hsupp
          exact mul_le_mul_of_nonneg_left
            ((weak_time_translation_bound E u du hu s).trans
              (mul_le_mul_of_nonneg_right hsupp.le (norm_nonneg du))) (rho_nonneg n s)
    _ = R * ‖du‖ := by rw [integral_mul_const,rho_integral_one,one_mul]

run_cmd Lean.logInfo "AGY18:UNIFORM_MOLLIFICATION_ERROR_END_NOT_PASS"

run_cmd recordShift "AFTER_COMPACT_TRANSLATION_HELPER"


run_cmd Lean.logInfo "AGY18:FINITE_GRID_BEGIN_NOT_PASS"

theorem weighted_lipschitz_family_totallyBounded
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Type) (v : I → TimeL2 E) (f : I → ℝ → E)
    (h : ℝ → ℝ) (hc : HasCompactSupport h) (hm : MemLp h 2 (volume : Measure ℝ))
    (hv : ∀ i, (v i : ℝ → E) =ᵐ[volume] fun t => h t • f i t)
    (B : ℝ) (hB : 0 ≤ B)
    (hlip : ∀ i t s, dist (f i t) (f i s) ≤ B * dist t s)
    (K : Set E) (hK : IsCompact K) (hmem : ∀ i t, f i t ∈ K) :
    TotallyBounded (Set.range v) := by
  classical
  let H : TimeL2 ℝ := hm.toLp h
  have hH : (H : ℝ → ℝ) =ᵐ[volume] h := hm.coeFn_toLp
  apply Metric.totallyBounded_of_finite_discretization
  intro eps heps
  let a : ℝ := eps / (4 * (‖H‖ + 1))
  have ha : 0 < a := div_pos heps (by positivity)
  have hBp : 0 < B + 1 := by linarith
  obtain ⟨T,hTsub,hTfin,hTcover⟩ := hc.finite_cover_balls (div_pos ha hBp)
  obtain ⟨D,hDsub,hDfin,hDcover⟩ := hK.finite_cover_balls ha
  letI : Fintype T := hTfin.fintype
  letI : Fintype D := hDfin.fintype
  have hchoose : ∀ i : I, ∀ t : T, ∃ d : D, dist (f i t) d < a := by
    intro i t
    obtain ⟨d,hd,hclose⟩ := Set.mem_iUnion₂.mp (hDcover (hmem i t))
    exact ⟨⟨d,hd⟩,Metric.mem_ball.mp hclose⟩
  choose q hq using hchoose
  let ix : Set.range v → I := fun x => Classical.choose x.property
  have hix : ∀ x : Set.range v, v (ix x) = x.val := fun x => Classical.choose_spec x.property
  let code : Set.range v → (T → D) := fun x t => q (ix x) t
  refine ⟨T → D, inferInstance, code, ?_⟩
  intro x y hxy
  have hpoint : ∀ r ∈ tsupport h, dist (f (ix x) r) (f (ix y) r) ≤ 4*a := by
    intro r hr
    obtain ⟨t,ht,hclose⟩ := Set.mem_iUnion₂.mp (hTcover hr)
    have hrt : dist r t < a/(B+1) := Metric.mem_ball.mp hclose
    have hrtB : B * dist r t ≤ a := by
      have hlt := (lt_div_iff₀ hBp).mp hrt
      have hd : 0 ≤ dist r t := dist_nonneg
      nlinarith
    have hcode : q (ix x) ⟨t,ht⟩ = q (ix y) ⟨t,ht⟩ := congrFun hxy ⟨t,ht⟩
    have hd1 := hq (ix x) ⟨t,ht⟩
    have hd2 := hq (ix y) ⟨t,ht⟩
    rw [← hcode] at hd2
    have hmid : dist (f (ix x) t) (f (ix y) t) ≤ 2*a := by
      have hh := dist_triangle (f (ix x) t) (q (ix x) ⟨t,ht⟩ : E) (f (ix y) t)
      rw [dist_comm (q (ix x) ⟨t,ht⟩ : E) (f (ix y) t)] at hh
      linarith
    have hh1 := hlip (ix x) r t
    have hh2 := hlip (ix y) r t
    have hh3 := dist_triangle (f (ix x) r) (f (ix x) t) (f (ix y) r)
    have hh4 := dist_triangle (f (ix x) t) (f (ix y) t) (f (ix y) r)
    rw [dist_comm (f (ix y) t) (f (ix y) r)] at hh4
    linarith
  have hnorm : ‖v (ix x) - v (ix y)‖ ≤ (4*a)*‖H‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hv (ix x),hv (ix y),Lp.coeFn_sub (v (ix x)) (v (ix y)),hH] with r hx hy hsub hh
    change (v (ix x) - v (ix y)) r = v (ix x) r - v (ix y) r at hsub
    rw [hsub,hx,hy,← smul_sub, norm_smul, hh]
    by_cases hr : r ∈ tsupport h
    · have hp := hpoint r hr
      rw [dist_eq_norm] at hp
      nlinarith [norm_nonneg (h r),norm_nonneg (f (ix x) r - f (ix y) r)]
    · have hz : h r = 0 := image_eq_zero_of_notMem_tsupport hr
      simp [hz]
  rw [dist_eq_norm,← hix x,← hix y]
  apply hnorm.trans_lt
  have hden : 0 < 4*(‖H‖+1) := by positivity
  have heq : a * (4*(‖H‖+1)) = eps := div_mul_cancel₀ eps hden.ne'
  nlinarith

run_cmd Lean.logInfo "AGY18:FINITE_GRID_END_NOT_PASS"

run_cmd recordShift "AFTER_COMPACT_GRID_HELPER"


def mollifierL
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (n : ℕ) :
    TimeL2 E →L[ℝ] TimeL2 E := by
  let q : TimeL2 E →ₗ[ℝ] TimeL2 E := {
    toFun := orbitMean (rho n)
    map_add' := by
      intro u v
      change (∫ s : ℝ, rho n s • timeTranslationL E s (u+v)) = _
      simp_rw [map_add,smul_add]
      exact integral_add (orbitMean_integrable (rho n) (rho_continuous n) (rho_hasCompactSupport n) u)
        (orbitMean_integrable (rho n) (rho_continuous n) (rho_hasCompactSupport n) v)
    map_smul' := by
      intro c u
      change (∫ s : ℝ, rho n s • timeTranslationL E s (c • u)) = _
      simp_rw [map_smul,smul_comm (rho n _) c]
      exact integral_smul c _ }
  apply q.mkContinuous 1
  intro u
  have he : (fun s : ℝ => |rho n s|) = rho n := funext fun s => abs_of_nonneg (rho_nonneg n s)
  simpa only [q,LinearMap.coe_mk,AddHom.coe_mk,he,rho_integral_one,one_mul] using orbitMean_norm_le (rho n) u

theorem mollifierL_apply
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (n : ℕ) (u : TimeL2 E) :
    mollifierL E n u = orbitMean (rho n) u := rfl

theorem mollified_cutoff_isCompactOperator
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (G : ClosedSubmodule ℝ (E × E))
    (hG : IsCompactOperator ((ContinuousLinearMap.fst ℝ E E).comp G.toSubmodule.subtypeL))
    (X : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E × TimeL2 E))
    (hx : ∀ v : X, ∀ᵐ t : ℝ ∂(volume : Measure ℝ), (v.val.1 t,v.val.2.2 t) ∈ G)
    (h : ℝ → ℝ) (hh : Continuous h) (hc : HasCompactSupport h)
    (M : TimeL2 E →L[ℝ] TimeL2 E)
    (hM : ∀ u, (M u : ℝ → E) =ᵐ[volume] fun t => h t • u t) (n : ℕ) :
    IsCompactOperator (M.comp ((mollifierL E n).comp
      ((ContinuousLinearMap.fst ℝ (TimeL2 E) (TimeL2 E × TimeL2 E)).comp X.toSubmodule.subtypeL))) := by
  let V := (ContinuousLinearMap.fst ℝ (TimeL2 E) (TimeL2 E × TimeL2 E)).comp X.toSubmodule.subtypeL
  let F := M.comp ((mollifierL E n).comp V)
  let I := {v : X // ‖v‖ ≤ 1}
  obtain ⟨K,hK,hmem⟩ := convolution_values_in_common_compact_set E G hG X hx
    (rho n) (rho_continuous n) (rho_hasCompactSupport n)
  obtain ⟨B,hB,hbound⟩ := time_convolution_uniform_operator_bound E (deriv (rho n))
    (rho_deriv_continuous n) (rho_deriv_hasCompactSupport n)
  have hval (i : I) : (F i.val : ℝ → E) =ᵐ[volume] fun t => h t • pointConvolution (rho n) i.val.val.1 t := by
    filter_upwards [hM (mollifierL E n (V i.val)),
      orbitMean_ae_pointConvolution (rho n) (rho_continuous n) (rho_hasCompactSupport n) i.val.val.1] with t ht hpt
    change M (mollifierL E n (V i.val)) t = h t • pointConvolution (rho n) i.val.val.1 t
    rw [ht]
    change h t • orbitMean (rho n) i.val.val.1 t = _
    rw [hpt]
  have hlip (i : I) (t s : ℝ) :
      dist (pointConvolution (rho n) i.val.val.1 t) (pointConvolution (rho n) i.val.val.1 s) ≤ B * dist t s := by
    have hd (r : ℝ) := Task0606MollifiedGraph.mollified_hasDerivAt i.val.val.1 (rho n)
      (rho_contDiff n) (rho_hasCompactSupport n) r
    have hh := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := B)
      (fun r (_ : r ∈ (Set.univ : Set ℝ)) => (hd r).hasDerivWithinAt)
      (fun r (_ : r ∈ (Set.univ : Set ℝ)) => (hbound _ r).trans (by
        have hu : ‖i.val.val.1‖ ≤ 1 := (norm_fst_le i.val.val).trans i.property
        nlinarith)) (Set.mem_univ s) (Set.mem_univ t)
    simpa only [dist_eq_norm] using hh
  have htb := weighted_lipschitz_family_totallyBounded E I (fun i => F i.val)
    (fun i => pointConvolution (rho n) i.val.val.1) h hc
    (hh.memLp_of_hasCompactSupport hc) hval B hB hlip K hK
    (fun i t => hmem i.val i.property t)
  have heq : Set.range (fun i : I => F i.val) = F '' Metric.closedBall 0 1 := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,by simpa only [Metric.mem_closedBall,dist_zero_right] using i.property,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,by simpa only [Metric.mem_closedBall,dist_zero_right] using hv⟩,rfl⟩
  rw [heq] at htb
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall F.toLinearMap zero_lt_one).mpr
    (htb.closure.isCompact_of_isClosed isClosed_closure)

run_cmd Lean.logInfo "AGY18:SMOOTHED_CUTOFF_COMPACT_END_NOT_PASS"

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
theorem operator_norm_convergence
    (U V : Type) [NormedAddCommGroup U] [NormedAddCommGroup V]
    [NormedSpace ℝ U] [NormedSpace ℝ V]
    (a : ℕ → U →L[ℝ] V) (b : U →L[ℝ] V)
    (h : Tendsto (fun n => ‖a n - b‖) atTop (𝓝 0)) : Tendsto a atTop (𝓝 b) := by
  exact tendsto_iff_norm_sub_tendsto_zero.mpr h

set_option maxHeartbeats 300000 in
theorem compact_time_cutoff_from_spatial_graph
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (G : ClosedSubmodule ℝ (E × E))
    (hG : IsCompactOperator ((ContinuousLinearMap.fst ℝ E E).comp G.toSubmodule.subtypeL))
    (X : ClosedSubmodule ℝ (TimeL2 E × TimeL2 E × TimeL2 E))
    (hx : ∀ v : X, Task0606GenericRegularity.WeakTimeDerivative E v.val.1 v.val.2.1 ∧
      (∀ᵐ r : ℝ ∂(volume : Measure ℝ), (v.val.1 r,v.val.2.2 r) ∈ G))
    (h : ℝ → ℝ) (hh : Continuous h) (hc : HasCompactSupport h)
    (C : X →L[ℝ] TimeL2 E)
    (hC : ∀ v : X, (C v : ℝ → E) =ᵐ[volume] fun r => h r • v.val.1 r) :
    IsCompactOperator C := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hh
  obtain ⟨M,_hMn,hM⟩ := scalar_time_multiplier E h hh.measurable (max B 0) (le_max_right _ _)
    (fun r => (by simpa only [Real.norm_eq_abs] using (hB r).trans (le_max_left B 0)))
  let V := (ContinuousLinearMap.fst ℝ (TimeL2 E) (TimeL2 E × TimeL2 E)).comp X.toSubmodule.subtypeL
  run_tac Lean.logInfo "AGY18:COMPACT_LIMIT_MULTIPLIER_READY"
  have heq : C = M.comp V := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    exact (hC v).trans (hM v.val.1).symm
  let F : ℕ → X →L[ℝ] TimeL2 E := fun n => M.comp ((mollifierL E n).comp V)
  have hcompact (n : ℕ) : IsCompactOperator (F n) :=
    mollified_cutoff_isCompactOperator E G hG X (fun v => (hx v).2) h hh hc M hM n
  run_tac Lean.logInfo "AGY18:COMPACT_LIMIT_SMOOTHED_READY"
  have hnorm (n : ℕ) : ‖F n - C‖ ≤ ‖M‖ * (2/((n:ℝ)+1)) := by
    apply (F n - C).opNorm_le_bound (mul_nonneg M.opNorm_nonneg (by positivity))
    intro v
    have hdv : ‖v.val.2.1‖ ≤ ‖v‖ := (norm_fst_le v.val.2).trans (norm_snd_le v.val)
    have hR : 0 ≤ (2:ℝ)/((n:ℝ)+1) := by positivity
    calc
      ‖(F n - C) v‖ = ‖M (mollifierL E n v.val.1 - v.val.1)‖ := by
        simp only [F,heq,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,map_sub]
        rfl
      _ ≤ ‖M‖ * ‖mollifierL E n v.val.1 - v.val.1‖ := M.le_opNorm _
      _ ≤ ‖M‖ * ((2/((n:ℝ)+1)) * ‖v.val.2.1‖) :=
        mul_le_mul_of_nonneg_left (weak_time_mollification_error E _ _ (hx v).1 n) M.opNorm_nonneg
      _ ≤ (‖M‖ * (2/((n:ℝ)+1))) * ‖v‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdv hR) M.opNorm_nonneg
  run_tac Lean.logInfo "AGY18:COMPACT_LIMIT_NORM_BOUND_READY"
  clear_value F
  have hrad : Tendsto (fun n : ℕ => (2:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [mul_zero,one_div,div_eq_mul_inv,one_mul] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)
  have hzero : Tendsto (fun n : ℕ => ‖F n - C‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => (F n - C).opNorm_nonneg) hnorm (by simpa only [mul_zero] using hrad.const_mul ‖M‖)
  run_tac Lean.logInfo "AGY18:COMPACT_LIMIT_NORM_CONVERGENCE_READY"
  have hlim : Tendsto F atTop (𝓝 C) := operator_norm_convergence _ _ F C hzero
  run_tac Lean.logInfo "AGY18:COMPACT_LIMIT_TOPOLOGY_READY"
  exact isCompactOperator_of_tendsto (F := F) (f := C) hlim (Eventually.of_forall hcompact)

run_cmd Lean.logInfo "AGY18:ORIGINAL_WEAK_JET_CUTOFF_COMPACT_END_NOT_PASS"

run_cmd recordShift "AFTER_COMPACT_APPROX_HELPER"

run_cmd Lean.logInfo "AGY18:CLOSED_CYLINDER_JET_BEGIN_NOT_PASS"
set_option synthInstance.maxHeartbeats 100000

/-- The literal triple of value, weak time derivative, and spatial output is
closed: the supplied exact inverse realizes it as a bounded projection range. -/
theorem closed_cylinder_jet_from_inverse
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →ₗ.[ℝ] E) (sig shift kap : ℝ)
    (hinv : ConstantEndInverse E T sig shift kap) :
    let L := TimeL2 E
    ∃ X : ClosedSubmodule ℝ (L × L × L),
      (∀ v : L × L × L, v ∈ X.toSubmodule ↔
        Task0606GenericRegularity.WeakTimeDerivative E v.1 v.2.1 ∧
        (∀ᵐ r : ℝ ∂(volume : Measure ℝ), (v.1 r,v.2.2 r) ∈ T.graph)) ∧
      ∃ (P : X →L[ℝ] L) (R : L →L[ℝ] X),
        (∀ v : X, let u := (v : L × L × L)
          P v = sig • u.2.1 + u.2.2 + shift • u.1) ∧
        R.comp P = ContinuousLinearMap.id ℝ X ∧
        P.comp R = ContinuousLinearMap.id ℝ L ∧
        (∀ f : L, let v := (R f : L × L × L)
          ‖v.1‖ ≤ kap⁻¹ * ‖f‖ ∧ ‖v.2.1‖ ≤ ‖f‖ ∧
          ‖v.2.2 + shift • v.1‖ ≤ ‖f‖) ∧
        IsCompactOperator ((ContinuousLinearMap.id ℝ X - R.comp P) : X →L[ℝ] X) ∧
        IsCompactOperator ((ContinuousLinearMap.id ℝ L - P.comp R) : L →L[ℝ] L) := by
  dsimp only
  classical
  let L := TimeL2 E
  let V := L × L × L
  let value : V →L[ℝ] L := ContinuousLinearMap.fst ℝ L (L × L)
  let dt : V →L[ℝ] L := (ContinuousLinearMap.fst ℝ L L).comp
    (ContinuousLinearMap.snd ℝ L (L × L))
  let sp : V →L[ℝ] L := (ContinuousLinearMap.snd ℝ L L).comp
    (ContinuousLinearMap.snd ℝ L (L × L))
  let P₀ : V →L[ℝ] L := sig • dt + sp + shift • value
  obtain ⟨R₀, hR, huniq⟩ := hinv
  have hPR (f : L) : P₀ (R₀ f) = f := ((hR f).1.2.2).symm
  let F : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - R₀.comp P₀
  let X : ClosedSubmodule ℝ V := ⟨F.ker, F.isClosed_ker⟩
  have hchar (v : V) : v ∈ X.toSubmodule ↔
      Task0606GenericRegularity.WeakTimeDerivative E v.1 v.2.1 ∧
      (∀ᵐ r : ℝ ∂(volume : Measure ℝ), (v.1 r,v.2.2 r) ∈ T.graph) := by
    constructor
    · intro hv
      have he : v - R₀ (P₀ v) = 0 := hv
      have hfix : R₀ (P₀ v) = v := (sub_eq_zero.mp he).symm
      have h := (hR (P₀ v)).1
      rw [hfix] at h
      exact ⟨h.1, h.2.1⟩
    · rintro ⟨hw, hg⟩
      have hfix : R₀ (P₀ v) = v := huniq v.1 v.2.1 v.2.2 (P₀ v) ⟨hw, hg, rfl⟩
      change v - R₀ (P₀ v) = 0
      exact sub_eq_zero.mpr hfix.symm
  have hRmem (f : L) : R₀ f ∈ X.toSubmodule := by
    apply (hchar _).mpr
    exact ⟨(hR f).1.1, (hR f).1.2.1⟩
  let P : X →L[ℝ] L := P₀.comp X.toSubmodule.subtypeL
  let R : L →L[ℝ] X := R₀.codRestrict X.toSubmodule hRmem
  have hleft : R.comp P = ContinuousLinearMap.id ℝ X := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    exact huniq v.val.1 v.val.2.1 v.val.2.2 (P v)
      ⟨((hchar v.val).mp v.property).1, ((hchar v.val).mp v.property).2, rfl⟩
  have hright : P.comp R = ContinuousLinearMap.id ℝ L := by
    apply ContinuousLinearMap.ext
    intro f
    exact hPR f
  refine ⟨X, hchar, P, R, (fun _ => rfl), hleft, hright, ?_, ?_, ?_⟩
  · intro f
    exact (hR f).2
  · have hz : ContinuousLinearMap.id ℝ X - R.comp P = 0 :=
      hleft ▸ sub_self (ContinuousLinearMap.id ℝ X)
    exact hz.symm ▸ isCompactOperator_zero
  · have hz : ContinuousLinearMap.id ℝ L - P.comp R = 0 :=
      hright ▸ sub_self (ContinuousLinearMap.id ℝ L)
    exact hz.symm ▸ isCompactOperator_zero

run_cmd Lean.logInfo "AGY18:CLOSED_CYLINDER_JET_END_NOT_PASS"

run_cmd recordShift "AFTER_CYLINDER_HELPER"

run_cmd Lean.logInfo "AGY18:HALF_CYLINDER_L2_BEGIN_NOT_PASS"

theorem positive_time_restriction_zero_extension
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    let muPos := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
    let Lpos := Lp E 2 muPos
    ∃ (Z : Lpos →L[ℝ] TimeL2 E) (J : TimeL2 E →L[ℝ] Lpos),
      (∀ f : Lpos, (fun r => Z f r) =ᵐ[volume] fun r => if 0 < r then f r else 0) ∧
      (∀ f : TimeL2 E, (fun r => J f r) =ᵐ[muPos] fun r => f r) := by
  dsimp only
  let S : Set ℝ := Ioi 0
  have hs : MeasurableSet S := isOpen_Ioi.measurableSet
  let muPos := (volume : Measure ℝ).restrict S
  let L := TimeL2 E
  let Lpos := Lp E 2 muPos
  have hr (f : L) : MemLp (fun r => f r) 2 muPos := (Lp.memLp f).mono_measure Measure.restrict_le_self
  let rmap : L → Lpos := fun f => (hr f).toLp _
  have hrv (f : L) : (fun r => rmap f r) =ᵐ[muPos] fun r => f r := (hr f).coeFn_toLp
  let rq : L →ₗ[ℝ] Lpos := {
    toFun := rmap
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [hrv (f+g), hrv f, hrv g, (Lp.coeFn_add f g).restrict,
        Lp.coeFn_add (rmap f) (rmap g)] with r h1 h2 h3 h4 h5
      change rmap (f+g) r = (rmap f + rmap g) r
      exact h1.trans (h4.trans ((congrArg₂ (· + ·) h2 h3).symm.trans h5.symm))
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [hrv (c • f), hrv f, (Lp.coeFn_smul c f).restrict,
        Lp.coeFn_smul c (rmap f)] with r h1 h2 h3 h4
      change rmap (c • f) r = (c • rmap f) r
      exact h1.trans (h3.trans ((congrArg (c • ·) h2).symm.trans h4.symm)) }
  have hrn (f : L) : ‖rq f‖ ≤ 1 * ‖f‖ := by
    change ‖(hr f).toLp _‖ ≤ 1 * ‖f‖
    rw [Lp.norm_toLp, one_mul, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  let J : L →L[ℝ] Lpos := rq.mkContinuous 1 hrn
  have hz (f : Lpos) : MemLp (S.indicator (fun r => f r)) 2 (volume : Measure ℝ) :=
    (memLp_indicator_iff_restrict hs).mpr (Lp.memLp f)
  let zmap : Lpos → L := fun f => (hz f).toLp _
  have hzv (f : Lpos) : (fun r => zmap f r) =ᵐ[volume] S.indicator (fun r => f r) := (hz f).coeFn_toLp
  let zq : Lpos →ₗ[ℝ] L := {
    toFun := zmap
    map_add' := by
      intro f g
      apply Lp.ext
      have ha := (ae_restrict_iff' hs).mp (Lp.coeFn_add f g)
      filter_upwards [hzv (f+g), hzv f, hzv g, ha,
        Lp.coeFn_add (zmap f) (zmap g)] with r h1 h2 h3 h4 h5
      change zmap (f+g) r = (zmap f + zmap g) r
      rw [h1, h5]
      change S.indicator (fun r => (f+g) r) r = zmap f r + zmap g r
      rw [h2, h3]
      by_cases hh : r ∈ S
      · simpa only [Set.indicator_of_mem hh, Pi.add_apply] using h4 hh
      · simp only [Set.indicator_of_notMem hh, add_zero]
    map_smul' := by
      intro c f
      apply Lp.ext
      have ha := (ae_restrict_iff' hs).mp (Lp.coeFn_smul c f)
      filter_upwards [hzv (c • f), hzv f, ha,
        Lp.coeFn_smul c (zmap f)] with r h1 h2 h3 h4
      change zmap (c • f) r = (c • zmap f) r
      rw [h1, h4]
      change S.indicator (fun r => (c • f) r) r = c • zmap f r
      rw [h2]
      by_cases hh : r ∈ S
      · simpa only [Set.indicator_of_mem hh, Pi.smul_apply] using h3 hh
      · simp only [Set.indicator_of_notMem hh, smul_zero] }
  have hzn (f : Lpos) : ‖zq f‖ ≤ 1 * ‖f‖ := by
    change ‖(hz f).toLp _‖ ≤ 1 * ‖f‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hs, one_mul]
    exact le_rfl
  let Z : Lpos →L[ℝ] L := zq.mkContinuous 1 hzn
  refine ⟨Z, J, ?_, hrv⟩
  intro f
  filter_upwards [hzv f] with r hr
  exact hr

theorem cutoff_half_cylinder_maps
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (chi : ℝ → ℝ) (Mchi : TimeL2 E →L[ℝ] TimeL2 E)
    (hM : ∀ f, (fun r => Mchi f r) =ᵐ[volume] fun r => chi r • f r)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (hz : ∀ r ≤ r₀, chi r = 0) :
    let muPos := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
    let Lpos := Lp E 2 muPos
    ∃ (extend : Lpos →L[ℝ] TimeL2 E) (restrict : TimeL2 E →L[ℝ] Lpos),
      (∀ f : Lpos, (fun r => extend f r) =ᵐ[volume]
        fun r => if 0 < r then chi r • f r else 0) ∧
      (∀ f : TimeL2 E, (fun r => restrict f r) =ᵐ[muPos] fun r => f r) ∧
      extend.comp restrict = Mchi := by
  dsimp only
  obtain ⟨Z, J, hZ, hJ⟩ := positive_time_restriction_zero_extension E
  refine ⟨Mchi.comp Z, J, ?_, hJ, ?_⟩
  · intro f
    filter_upwards [hM (Z f), hZ f] with r hm he
    change Mchi (Z f) r = _
    rw [hm, he]
    split_ifs <;> simp only [smul_zero]
  · apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    have hj := (ae_restrict_iff' isOpen_Ioi.measurableSet).mp (hJ f)
    filter_upwards [hM (Z (J f)), hZ (J f), hM f, hj] with r hm he hm' hj'
    change Mchi (Z (J f)) r = Mchi f r
    rw [hm, he, hm']
    by_cases hr : 0 < r
    · simp only [if_pos hr, hj' hr]
    · simp only [if_neg hr, smul_zero, hz r ((le_of_not_gt hr).trans hr₀.le), zero_smul]

run_cmd Lean.logInfo "AGY18:HALF_CYLINDER_L2_END_NOT_PASS"

run_cmd recordShift "AFTER_HALF_HELPER"


run_cmd Lean.logInfo "AGY18:FULL_GENERIC_CYLINDER_BEGIN_NOT_PASS"

theorem closed_cylinder_with_compact_cutoffs_from_inverse
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →ₗ.[ℝ] E) (sig shift kap : ℝ)
    (G : ClosedSubmodule ℝ (E × E)) (hGeq : G.toSubmodule = T.graph)
    (hG : IsCompactOperator ((ContinuousLinearMap.fst ℝ E E).comp G.toSubmodule.subtypeL))
    (hinv : ConstantEndInverse E T sig shift kap) :
    let L := TimeL2 E
∃ X : ClosedSubmodule ℝ (L × L × L),
        (∀ v : L × L × L, v ∈ X.toSubmodule ↔
          Task0606GenericRegularity.WeakTimeDerivative E v.1 v.2.1 ∧
          (∀ᵐ r : ℝ ∂(volume : Measure ℝ), (v.1 r,v.2.2 r) ∈ T.graph)) ∧
        ∃ (P : X →L[ℝ] L) (R : L →L[ℝ] X),
          (∀ v : X, let u := (v : L × L × L)
            P v = sig • u.2.1 + u.2.2 + shift • u.1) ∧
          R.comp P = ContinuousLinearMap.id ℝ X ∧
          P.comp R = ContinuousLinearMap.id ℝ L ∧
          (∀ f : L, let v := (R f : L × L × L)
            ‖v.1‖ ≤ kap⁻¹ * ‖f‖ ∧ ‖v.2.1‖ ≤ ‖f‖ ∧
            ‖v.2.2 + shift • v.1‖ ≤ ‖f‖) ∧
          IsCompactOperator ((ContinuousLinearMap.id ℝ X - R.comp P) : X →L[ℝ] X) ∧
          IsCompactOperator ((ContinuousLinearMap.id ℝ L - P.comp R) : L →L[ℝ] L) ∧
          ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ r, |χ r| ≤ 1) →
            HasCompactSupport (deriv χ) →
            ∃ (Xχ : X →L[ℝ] X) (Mχ : L →L[ℝ] L) (Cχ : X →L[ℝ] L),
              (∀ f : L, (fun r : ℝ => Mχ f r) =ᵐ[volume] fun r => χ r • f r) ∧
              (∀ v : X, let u := (v : L × L × L); let w := (Xχ v : L × L × L)
                (fun r : ℝ => w.1 r) =ᵐ[volume] (fun r => χ r • u.1 r) ∧
                (fun r : ℝ => w.2.1 r) =ᵐ[volume]
                  (fun r => χ r • u.2.1 r + deriv χ r • u.1 r) ∧
                (fun r : ℝ => w.2.2 r) =ᵐ[volume] (fun r => χ r • u.2.2 r)) ∧
              (∀ v : X, (fun r : ℝ => Cχ v r) =ᵐ[volume]
                fun r => (sig * deriv χ r) • (v : L × L × L).1 r) ∧
              P.comp Xχ = Mχ.comp P + Cχ ∧
              IsCompactOperator (Cχ : X → L) ∧
              (∀ r₀ : ℝ, 0 < r₀ → (∀ r ≤ r₀, χ r = 0) →
                let muPos := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
                let Lpos := Lp E 2 muPos
                ∃ (extend : Lpos →L[ℝ] L) (restrict : L →L[ℝ] Lpos)
                  (extendJet : X →L[ℝ] X),
                  (∀ f : Lpos, (fun r : ℝ => extend f r) =ᵐ[volume]
                    fun r => if 0 < r then χ r • f r else 0) ∧
                  (∀ f : L, (fun r : ℝ => restrict f r) =ᵐ[muPos] fun r => f r) ∧
                  extend.comp restrict = Mχ ∧ extendJet = Xχ) := by
  dsimp only
  obtain ⟨X,hX,P,R,hP,hRP,hPR,hest,hcl,hcr⟩ := closed_cylinder_jet_from_inverse E T sig shift kap hinv
  refine ⟨X,hX,P,R,hP,hRP,hPR,hest,hcl,hcr,?_⟩
  intro chi hchi hb hc
  obtain ⟨Xchi,Mchi,Cchi,hM,hjet,hC,hcomm⟩ := cutoff_jet_maps_and_exact_commutator
    E T sig shift X hX P hP chi hchi hb hc
  refine ⟨Xchi,Mchi,Cchi,hM,hjet,hC,hcomm,?_,?_⟩
  · apply compact_time_cutoff_from_spatial_graph E G hG X
      (fun v => ⟨((hX v.val).mp v.property).1,?_⟩)
      (fun r => sig * deriv chi r)
      (continuous_const.mul (hchi.continuous_deriv (by simp))) hc.mul_left Cchi hC
    change ∀ᵐ r : ℝ ∂(volume : Measure ℝ), (v.val.1 r,v.val.2.2 r) ∈ G.toSubmodule
    rw [hGeq]
    exact ((hX v.val).mp v.property).2
  · intro r0 hr0 hz
    obtain ⟨extend,restrict,he,hr,heq⟩ := cutoff_half_cylinder_maps E chi Mchi hM r0 hr0 hz
    exact ⟨extend,restrict,Xchi,he,hr,heq,rfl⟩

run_cmd Lean.logInfo "AGY18:FULL_GENERIC_CYLINDER_END_NOT_PASS"

run_cmd recordShift "AFTER_FULL_CYLINDER_HELPER"


run_cmd recordShift "GENERIC_BOTH_END_SUPPLY_BEGIN"

theorem both_end_slots_from_fixed_supply
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : Bool → E →ₗ.[ℝ] E) (G : Bool → ClosedSubmodule ℝ (E × E))
    (hGeq : ∀ s, (G s).toSubmodule = (T s).graph)
    (hG : ∀ s, IsCompactOperator ((ContinuousLinearMap.fst ℝ E E).comp (G s).toSubmodule.subtypeL))
    (hsupply : ∃ eta : ℝ, 0 < eta ∧ ∀ delta : ℝ, 0 < delta → delta < eta/2 →
      ∀ sig : Bool → ℝ, (∀ s, sig s = 1 ∨ sig s = -1) → ∀ s : Bool,
        EndSlotBounds E (T s) (if s then (0:ℝ) else -delta) (if s then eta else delta) ∧
        ConstantEndInverse E (T s) (sig s) (if s then (0:ℝ) else -delta) (if s then eta else delta)) :
let L := TimeL2 E
  ∃ eta : ℝ, 0 < eta ∧
    ∀ (delta : ℝ), 0 < delta → delta < eta / 2 →
    ∀ (sig : Bool → ℝ), (∀ s, sig s = 1 ∨ sig s = -1) →
    let shift := fun s : Bool => if s then (0 : ℝ) else -delta
    let kap := fun s : Bool => if s then eta else delta
    ∀ s : Bool,
      (∀ v : (T s).domain,
        kap s * ‖(v : E)‖ ≤ ‖T s v + shift s • (v : E)‖) ∧
      (∀ a : ℝ, |a| < kap s →
        ∃ Q : E →L[ℝ] E,
          ‖Q‖ ≤ (kap s - |a|)⁻¹ ∧
          (∀ f : E, (Q f, f + (a - shift s) • Q f) ∈ (T s).graph) ∧
          (∀ u v : E, (u,v) ∈ (T s).graph → Q (v + (shift s - a) • u) = u)) ∧
      ∃ X : ClosedSubmodule ℝ (L × L × L),
        (∀ v : L × L × L, v ∈ X.toSubmodule ↔
          Task0606GenericRegularity.WeakTimeDerivative E v.1 v.2.1 ∧
          (∀ᵐ r : ℝ ∂(volume : Measure ℝ), (v.1 r,v.2.2 r) ∈ (T s).graph)) ∧
        ∃ (P : X →L[ℝ] L) (R : L →L[ℝ] X),
          (∀ v : X, let u := (v : L × L × L)
            P v = sig s • u.2.1 + u.2.2 + shift s • u.1) ∧
          R.comp P = ContinuousLinearMap.id ℝ X ∧
          P.comp R = ContinuousLinearMap.id ℝ L ∧
          (∀ f : L, let v := (R f : L × L × L)
            ‖v.1‖ ≤ (kap s)⁻¹ * ‖f‖ ∧ ‖v.2.1‖ ≤ ‖f‖ ∧
            ‖v.2.2 + shift s • v.1‖ ≤ ‖f‖) ∧
          IsCompactOperator ((ContinuousLinearMap.id ℝ X - R.comp P) : X →L[ℝ] X) ∧
          IsCompactOperator ((ContinuousLinearMap.id ℝ L - P.comp R) : L →L[ℝ] L) ∧
          ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ r, |χ r| ≤ 1) →
            HasCompactSupport (deriv χ) →
            ∃ (Xχ : X →L[ℝ] X) (Mχ : L →L[ℝ] L) (Cχ : X →L[ℝ] L),
              (∀ f : L, (fun r : ℝ => Mχ f r) =ᵐ[volume] fun r => χ r • f r) ∧
              (∀ v : X, let u := (v : L × L × L); let w := (Xχ v : L × L × L)
                (fun r : ℝ => w.1 r) =ᵐ[volume] (fun r => χ r • u.1 r) ∧
                (fun r : ℝ => w.2.1 r) =ᵐ[volume]
                  (fun r => χ r • u.2.1 r + deriv χ r • u.1 r) ∧
                (fun r : ℝ => w.2.2 r) =ᵐ[volume] (fun r => χ r • u.2.2 r)) ∧
              (∀ v : X, (fun r : ℝ => Cχ v r) =ᵐ[volume]
                fun r => (sig s * deriv χ r) • (v : L × L × L).1 r) ∧
              P.comp Xχ = Mχ.comp P + Cχ ∧
              IsCompactOperator (Cχ : X → L) ∧
              (∀ r₀ : ℝ, 0 < r₀ → (∀ r ≤ r₀, χ r = 0) →
                let muPos := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
                let Lpos := Lp E 2 muPos
                ∃ (extend : Lpos →L[ℝ] L) (restrict : L →L[ℝ] Lpos)
                  (extendJet : X →L[ℝ] X),
                  (∀ f : Lpos, (fun r : ℝ => extend f r) =ᵐ[volume]
                    fun r => if 0 < r then χ r • f r else 0) ∧
                  (∀ f : L, (fun r : ℝ => restrict f r) =ᵐ[muPos] fun r => f r) ∧
                  extend.comp restrict = Mχ ∧ extendJet = Xχ) := by
  dsimp only
  obtain ⟨eta,heta,hs⟩ := hsupply
  refine ⟨eta,heta,?_⟩
  intro delta hd hsmall sig hsig s
  obtain ⟨hb,hi⟩ := hs delta hd hsmall sig hsig s
  exact ⟨hb.2.1,hb.2.2,closed_cylinder_with_compact_cutoffs_from_inverse E (T s)
    (sig s) (if s then (0:ℝ) else -delta) (if s then eta else delta) (G s) (hGeq s) (hG s) hi⟩

run_cmd recordShift "GENERIC_BOTH_END_SUPPLY_END"

run_cmd Lean.logInfo "AGY18:FULL_FIRST_CONTRACT_BEGIN_NOT_PASS"

theorem original_rc_normalized_native_hessian_has_its_maximal_domain_and_kernel :
    original_rc_normalized_native_hessian_has_its_maximal_domain_and_kernelExpected := by
  intro m hm n hnu hlarge z₀ lambda hlo
  dsimp only
  have hk := end_kernel_values m hm n hnu hlarge z₀ lambda hlo
  exact ⟨(fun s => end_maximal_domain m hm n hnu hlarge z₀ lambda s),
    hk.1, hk.2.1, hk.2.2, common_positive_gap m hm n hnu hlarge z₀ lambda⟩

run_cmd Lean.logInfo "AGY18:FULL_FIRST_CONTRACT_END_NOT_PASS"


run_cmd recordShift "FULL_ORIGINAL_CYLINDER_BEGIN"

theorem original_rc_shifted_cylinder_inverses_supply_both_end_slots :
    original_rc_shifted_cylinder_inverses_supply_both_end_slotsExpected := by
  intro m hm n hnu hlarge z₀ lambda hlo
  run_tac (liftM (recordShift "FULL_CYLINDER_BINDERS_ENTERED") : Lean.Elab.Tactic.TacticM Unit)
  exact both_end_slots_from_fixed_supply
    (H (sourceRepresentative m) (n:ℝ))
    (fun s => minimalHessian (sourceRepresentative m) hnu z₀
      (endConnection m hm lambda s).form (endConnection m hm lambda s).mem_su2
      (endConnection m hm lambda s).smooth)
    (fun s => nativeClosedGraph (sourceRepresentative m) hnu z₀
      (endConnection m hm lambda s).form (endConnection m hm lambda s).mem_su2
      (endConnection m hm lambda s).smooth)
    (fun _ => rfl)
    (fun s => (end_adjoint_and_compact m hm n hnu hlarge z₀ lambda s).2)
    (actual_rc_constant_time_inverse m hm n hnu hlarge z₀ lambda hlo)

run_cmd recordShift "FULL_ORIGINAL_CYLINDER_END"

end KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
