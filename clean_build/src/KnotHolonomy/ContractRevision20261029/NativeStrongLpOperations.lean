import KnotHolonomy.ContractRevision20261020.NativeLinearLpConvergence
import Mathlib.MeasureTheory.Function.Holder

/-! Strong Lp limits under finite sums, finite basis reconstruction, and
the public Holder continuous bilinear map. These lemmas retain the exact
functions supplied by their callers, including their identified limits. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261029.NativeStrongLpOperations
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

theorem finite_sum_tendsto_eLpNorm
    {X E I T : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [Fintype I]
    (μ : Measure X) (p : ℝ≥0∞) (hp : 1 ≤ p) (l : Filter T)
    (f : I → T → X → E) (g : I → X → E)
    (h : ∀ i, Tendsto (fun N => eLpNorm (f i N-g i) p μ) l (𝓝 0)) :
    Tendsto (fun N => eLpNorm
      ((fun x => ∑ i, f i N x)-(fun x => ∑ i, g i x)) p μ) l (𝓝 0) := by
  have hsum : Tendsto (fun N => ∑ i, eLpNorm (f i N-g i) p μ) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => h i)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
  intro N
  dsimp only
  rw [show ((fun x => ∑ i, f i N x)-(fun x => ∑ i, g i x)) =
      ∑ i, (f i N-g i) by funext x; simp only [Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib]]
  exact eLpNorm_sum_le hp

theorem basis_memLp {X E I : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (b : Module.Basis I ℝ E) (μ : Measure X) (p : ℝ≥0∞) (f : X → E)
    (hf : ∀ i, MemLp (fun x => b.repr (f x) i) p μ) : MemLp f p μ := by
  have h (i : I) : MemLp (fun x => b.repr (f x) i • b i) p μ :=
    (ContinuousLinearMap.toSpanSingleton ℝ (b i)).comp_memLp' (hf i)
  have heq : (fun x => ∑ i, b.repr (f x) i • b i) = f := by
    funext x
    exact b.sum_repr (f x)
  rw [← heq]
  exact memLp_finsetSum Finset.univ (fun i _ => h i)

theorem basis_tendsto_eLpNorm
    {X E I T : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (b : Module.Basis I ℝ E) (μ : Measure X) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (l : Filter T) (f : T → X → E) (g : X → E)
    (hf : ∀ N i, AEStronglyMeasurable (fun x => b.repr (f N x) i) μ)
    (hg : ∀ i, AEStronglyMeasurable (fun x => b.repr (g x) i) μ)
    (h : ∀ i, Tendsto (fun N => eLpNorm
      ((fun x => b.repr (f N x) i)-(fun x => b.repr (g x) i)) p μ) l (𝓝 0)) :
    Tendsto (fun N => eLpNorm (f N-g) p μ) l (𝓝 0) := by
  have hi (i : I) := nativeContinuousLinearMap_Lp_tendsto μ p
    (ContinuousLinearMap.toSpanSingleton ℝ (b i)) l
    (fun N x => b.repr (f N x) i) (fun x => b.repr (g x) i)
    (fun N => hf N i) (hg i) (h i)
  have hs := finite_sum_tendsto_eLpNorm μ p hp l
    (fun i N x => b.repr (f N x) i • b i) (fun i x => b.repr (g x) i • b i) hi
  simpa only [b.sum_repr] using hs

theorem bilinear_tendsto_eLpNorm
    {X E F G T : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure X) (p q r : ℝ≥0∞) [ENNReal.HolderTriple p q r]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (B : E →L[ℝ] F →L[ℝ] G) (l : Filter T)
    (f : T → X → E) (g : T → X → F) (f0 : X → E) (g0 : X → F)
    (hf : ∀ N, MemLp (f N) p μ) (hg : ∀ N, MemLp (g N) q μ)
    (hf0 : MemLp f0 p μ) (hg0 : MemLp g0 q μ)
    (hfc : Tendsto (fun N => eLpNorm (f N-f0) p μ) l (𝓝 0))
    (hgc : Tendsto (fun N => eLpNorm (g N-g0) q μ) l (𝓝 0)) :
    Tendsto (fun N => eLpNorm
      ((fun x => B (f N x) (g N x))-(fun x => B (f0 x) (g0 x))) r μ) l (𝓝 0) := by
  have hfl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f0 hf0).mpr hfc
  have hgl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg g0 hg0).mpr hgc
  have heq (a : X → E) (b : X → F) (ha : MemLp a p μ) (hb : MemLp b q μ) :
      B.holderL μ p q r (ha.toLp a) (hb.toLp b) =
        (B.memLp_of_bilin r ha hb).toLp (fun x => B (a x) (b x)) := by
    apply Lp.ext
    filter_upwards [B.coeFn_holder (r := r) (ha.toLp a) (hb.toLp b),
      ha.coeFn_toLp, hb.coeFn_toLp, (B.memLp_of_bilin r ha hb).coeFn_toLp]
      with x hx hax hbx hcx
    change (B.holder r (ha.toLp a) (hb.toLp b)) x = _
    rw [hx, hax, hbx, hcx]
  have hc := ((B.holderL μ p q r).continuous₂.tendsto (hf0.toLp f0, hg0.toLp g0)).comp
    (hfl.prodMk_nhds hgl)
  change Tendsto (fun N => B.holderL μ p q r ((hf N).toLp (f N)) ((hg N).toLp (g N))) l
    (𝓝 (B.holderL μ p q r (hf0.toLp f0) (hg0.toLp g0))) at hc
  simp only [heq] at hc
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun N x => B (f N x) (g N x)) (fun N => B.memLp_of_bilin r (hf N) (hg N))
    (fun x => B (f0 x) (g0 x)) (B.memLp_of_bilin r hf0 hg0)).mp hc

#print axioms bilinear_tendsto_eLpNorm
#print axioms basis_tendsto_eLpNorm
end KnotHolonomy.ContractRevision20261029.NativeStrongLpOperations
