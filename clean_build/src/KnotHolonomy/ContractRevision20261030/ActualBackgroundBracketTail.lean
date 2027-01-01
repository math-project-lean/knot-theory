import KnotHolonomy.ContractRevision20261030.ActualBackgroundCoreJetBounds
import KnotHolonomy.ContractRevision20261021.CoreBracketBounds

/-!
SOURCE ONLY, not kernel checked in this session.

One direction required for compactness of the SAME original background
bracket: each actual output jet on the literal attached-time tail has an
operator-bound envelope tending to zero. The fixed background is an
original smooth core; it is NOT assumed compactly supported. Every source
core has the original order k+1, and the terminal background jet uses only
its given L2 norm. No extra derivative or decay rate is introduced.

This is still a core estimate, not a completed compactness or Fredholm
claim. Its extension to the original completion must use the prescribed
core sequence and the same completed bracket.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketTail
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeNormProductBounds
open KnotHolonomy.ContractRevision20261021.CoreJetNormBounds
open KnotHolonomy.ContractRevision20261021.CoreGlobalJetL4
open KnotHolonomy.ContractRevision20261021.ActualTensorCommutatorJets
open KnotHolonomy.ContractRevision20261029.ActualConfigurationJetTails
open KnotHolonomy.ContractRevision20261030.ActualBackgroundCoreJetBounds

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

abbrev backgroundCore (k : ℕ) :=
  KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 k

abbrev backgroundCoreJet (a : ASDAdjoint.CovariantTensor S.bundle 1) (j : ℕ) :=
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
    ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (fun _ => 1) a j

abbrev backgroundCoreNorm (k : ℕ) (a : backgroundCore S k) :=
  ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 k a‖ₑ

include hS in
theorem actualBackgroundCore_product_tail_envelope
    (k : ℕ) (hk : 2 ≤ k) (j : ℕ) (hj : j ≤ k) (i : Fin (j+1))
    (a : backgroundCore S k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ e : ℕ → ℝ≥0∞, (∀ n, e n < ⊤) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ n (b : backgroundCore S (k+1)),
        eLpNorm (fun q => ‖backgroundCoreJet S a.val.val i.val q‖ *
          ‖backgroundCoreJet S b.val.val (j-i.val) q‖) 2
          (S.measure.restrict (actualConfigurationTail S n)) ≤
            e n * backgroundCoreNorm S (k+1) b := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  by_cases hi : i.val < k
  · obtain ⟨L,hL,hLb⟩ := originalCoreJet_global_L4_jet_norm_bound
      S hS 1 (k+1) (j-i.val) (by omega)
    let aa := backgroundCoreJet S a.val.val i.val
    have ha4 : MemLp aa 4 S.measure := originalCoreJet_global_memLp_four
      S hS 1 k i.val hi a
    let e (n : ℕ) := L * eLpNorm aa 4 (S.measure.restrict (actualConfigurationTail S n))
    have he (n : ℕ) : e n < ⊤ :=
      ENNReal.mul_lt_top hL (ha4.restrict (actualConfigurationTail S n)).eLpNorm_lt_top
    have ht : Tendsto e atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul
        (actualBackgroundCore_jet_tail_L4 S hS k i.val hi a) (Or.inr hL.ne)
    refine ⟨e,he,ht,?_⟩
    intro n b
    let bb := backgroundCoreJet S b.val.val (j-i.val)
    have hbb : MemLp bb 2 S.measure := b.val.property.2 ⟨j-i.val,by omega⟩
    have hb4 : eLpNorm bb 4 (S.measure.restrict (actualConfigurationTail S n)) ≤
        L * backgroundCoreNorm S (k+1) b :=
      (eLpNorm_mono_measure bb Measure.restrict_le_self).trans (hLb b)
    calc
      _ ≤ eLpNorm aa 4 (S.measure.restrict (actualConfigurationTail S n)) *
          eLpNorm bb 4 (S.measure.restrict (actualConfigurationTail S n)) :=
        nativeNormProduct_eLpNorm_two_le_four
          (S.measure.restrict (actualConfigurationTail S n)) aa bb
          (ha4.restrict (actualConfigurationTail S n)).aestronglyMeasurable
          (hbb.restrict (actualConfigurationTail S n)).aestronglyMeasurable
      _ ≤ eLpNorm aa 4 (S.measure.restrict (actualConfigurationTail S n)) *
          (L * backgroundCoreNorm S (k+1) b) := _root_.mul_le_mul_right hb4 _
      _ = _ := by dsimp only [e]; ac_rfl
  · have hik : i.val = k := by omega
    have hl0 : j-i.val = 0 := by omega
    obtain ⟨L,hL,hLb⟩ := originalCoreJet_global_Linfty_jet_norm_bound
      S hS 1 (k+1) 0 (by omega)
    let aa := backgroundCoreJet S a.val.val i.val
    have ha2 : MemLp aa 2 S.measure := a.val.property.2 ⟨i.val,by omega⟩
    let e (n : ℕ) := L * eLpNorm aa 2 (S.measure.restrict (actualConfigurationTail S n))
    have he (n : ℕ) : e n < ⊤ :=
      ENNReal.mul_lt_top hL (ha2.restrict (actualConfigurationTail S n)).eLpNorm_lt_top
    have ht : Tendsto e atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul
        (actualBackgroundCore_jet_tail_L2 S k a ⟨i.val,by omega⟩) (Or.inr hL.ne)
    refine ⟨e,he,ht,?_⟩
    intro n b
    let bb := backgroundCoreJet S b.val.val (j-i.val)
    have hbb : MemLp bb 2 S.measure := b.val.property.2 ⟨j-i.val,by omega⟩
    have hbtop : eLpNorm bb ⊤ (S.measure.restrict (actualConfigurationTail S n)) ≤
        L * backgroundCoreNorm S (k+1) b := by
      apply (eLpNorm_mono_measure bb Measure.restrict_le_self).trans
      dsimp only [bb,backgroundCoreJet]
      rw [hl0]
      exact hLb b
    calc
      _ ≤ eLpNorm aa 2 (S.measure.restrict (actualConfigurationTail S n)) *
          eLpNorm bb ⊤ (S.measure.restrict (actualConfigurationTail S n)) :=
        nativeNormProduct_eLpNorm_two_le_top
          (S.measure.restrict (actualConfigurationTail S n)) aa bb
          (ha2.restrict (actualConfigurationTail S n)).aestronglyMeasurable
          (hbb.restrict (actualConfigurationTail S n)).aestronglyMeasurable
      _ ≤ eLpNorm aa 2 (S.measure.restrict (actualConfigurationTail S n)) *
          (L * backgroundCoreNorm S (k+1) b) := _root_.mul_le_mul_right hbtop _
      _ = _ := by dsimp only [e]; ac_rfl

include hS in
/-- The radius/envelope depends on the fixed background core and jet order,
and precedes EVERY original source core. This is operator-norm smallness
on the actual tail, rather than pointwise convergence for individual inputs. -/
theorem actualBackgroundCore_bracket_jet_tail_envelope
    (k : ℕ) (hk : 2 ≤ k) (j : ℕ) (hj : j ≤ k) (a : backgroundCore S k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ e : ℕ → ℝ≥0∞, (∀ n, e n < ⊤) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ n (b : backgroundCore S (k+1)),
        eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) (nativeTensorCommutator S.bundle a.val.val b.val.val) j) 2
          (S.measure.restrict (actualConfigurationTail S n)) ≤
            e n * backgroundCoreNorm S (k+1) b := by
  classical
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  choose e he ht hb using fun i : Fin (j+1) =>
    actualBackgroundCore_product_tail_envelope S hS k hk j hj i a
  let eSum (n : ℕ) : ℝ≥0∞ := ∑ i : Fin (j+1), e i n
  have hsfin (n : ℕ) : eSum n < ⊤ := ENNReal.sum_lt_top.mpr (fun i _ => he i n)
  have hst : Tendsto eSum atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun i _ => ht i)
  let E (n : ℕ) := (2 : ℝ≥0∞)^(j+1) * eSum n
  refine ⟨E,fun n => ENNReal.mul_lt_top (by finiteness) (hsfin n),?_,?_⟩
  · simpa only [mul_zero] using ENNReal.Tendsto.const_mul hst
      (Or.inr (show (2 : ℝ≥0∞)^(j+1) ≠ ⊤ by finiteness))
  · intro n b
    have hprod (i l : ℕ) (hil : i+l=j) :
        eLpNorm (fun q => ‖backgroundCoreJet S a.val.val i q‖ *
          ‖backgroundCoreJet S b.val.val l q‖) 2
          (S.measure.restrict (actualConfigurationTail S n)) ≤
            eSum n * backgroundCoreNorm S (k+1) b := by
      let ii : Fin (j+1) := ⟨i,by omega⟩
      have h := hb ii n b
      dsimp only [ii] at h
      rw [show j-i=l by omega] at h
      have hisum : e ii n ≤ eSum n :=
        Finset.single_le_sum (fun q _ => (bot_le : (0 : ℝ≥0∞) ≤ e q n))
          (Finset.mem_univ ii)
      exact h.trans (_root_.mul_le_mul_left hisum _)
    have h := actualTensorCommutator_allJet_eLpNorm_two_bound
      S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint
      (S.measure.restrict (actualConfigurationTail S n)) j a.val.val b.val.val
      a.val.property.1 b.val.property.1 (eSum n * backgroundCoreNorm S (k+1) b) hprod
    simpa only [E,mul_assoc] using h

#print axioms actualBackgroundCore_product_tail_envelope
#print axioms actualBackgroundCore_bracket_jet_tail_envelope
end KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketTail
end
