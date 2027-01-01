import NaturalLine
import PullOne
import PointSymbol
noncomputable section
namespace Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeInvariantSmoothing NativePositiveWeights P036OriginalTargetDensity
open P053N12OriginalChannelDifferential P043ChannelMeasureTransport
open Filter Set
open scoped BigOperators ContDiff Topology RealInnerProductSpace InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1820000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 10300
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
universe u v w s
variable (D : OriginalNativeAnalyticChannel.{u,v})
    (S : OriginalNativeAnalyticChannel.{w,s})
    (i : D.atlas.Chart) (x : D.atlas.Model) (j : S.atlas.Chart) (y : S.atlas.Model)
    (L : D.atlas.Model ≃L[ℝ] S.atlas.Model) (J : S.colour j ≃ₗᵢ[ℝ] D.colour i)
local notation "DA" => D.atlas
local notation "DW" => coreEquiv (D.ordered 1).toNativeLinearTransport D.weight
local notation "i1" => NativeOrdered (DA).dimension 1 (D.colour i)

local notation "pD" => (DA).projection i

theorem weighted_germ
    (r : D.SourceCore) (f : D.Base → ℝ) (u b : (DA).Model → i1) (a : (DA).Model → ℝ)
    (hs : ∀ᶠ y in 𝓝 x, r.val i y = f (pD y) • u y)
    (hb : ∀ᶠ y in 𝓝 x, b y = a y • u y)
    (hw : ∀ᶠ y in 𝓝 x, f (pD y) ≠ 0 → D.weight.val (pD y) = a y) :
    ((DW) r).val i =ᶠ[𝓝 x] fun y => f (pD y) • b y := by
  filter_upwards [hs,hb,hw] with y h1 h2 h3
  change D.weight.val (pD y) • r.val i y = _
  rw [h1,h2,smul_comm (D.weight.val (pD y)) (f (pD y))]
  by_cases h : f (pD y) = 0
  · rw [h,zero_smul,zero_smul]
  rw [h3 h]

theorem inactive_product
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (g : E → ℝ) (u : V)
    (z : E) (hg : ∀ y, 0 ≤ g y) (hz : g z = 0) (v : E) :
    fderiv ℝ g z v • u = 0 := by
  have h : IsLocalMin g z := Filter.Eventually.of_forall fun q => hz.le.trans (hg q)
  rw [h.fderiv_eq_zero,ContinuousLinearMap.zero_apply,zero_smul]

theorem cut_regular
    (BL : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
    (hx : x ∈ (DA).domain i)
    (s : D.SourceCore) (t : D.TargetCore) (f : D.Base → ℝ)
    (hpos : ∀ p, 0 ≤ f p)
    (hf : DifferentiableAt ℝ (fun y => f (pD y)) x)
    (u b : (DA).Model → i1) (a : (DA).Model → ℝ)
    (hd : DifferentiableAt ℝ b x)
    (hs : ∀ᶠ y in 𝓝 x, s.val i y = f (pD y) • u y)
    (hb : ∀ᶠ y in 𝓝 x, b y = a y • u y)
    (hw : ∀ᶠ y in 𝓝 x, f (pD y) ≠ 0 → D.weight.val (pD y) = a y)
    (ht : observe D i x t = f (pD x) • project D.metric D.hodge i x
      ((a x)⁻¹ • orderedCovariantTensor D.connection i b x))
    (m : ℝ) (hm : valueSq D i x (u x) = m) :
    SymbolAt D (nativeCore D BL s - t) f (pD x) m := by
  have hW := weighted_germ D i x s f u b a hs hb hw
  by_cases h : f (pD x) = 0
  · have ht₀ : observe D i x t = f (pD x) • project D.metric D.hodge i x
        ((D.weight.val (pD x))⁻¹ • orderedCovariantTensor D.connection i b x) := by
      rw [ht,h,zero_smul,zero_smul]
    let a' := (D.weight.val (pD x))⁻¹ • b x
    have ha : b x = D.weight.val (pD x) • a' :=
      (smul_inv_smul₀ (D.weight.pos _).ne' _).symm
    refine ⟨i,x,u x,hx,rfl,(native_gap D BL i x s t hx _ hf b hd a' ha hW ht₀).trans ?_,hm⟩
    unfold sym
    apply congrArg (project D.metric D.hodge i x)
    apply ContinuousMultilinearMap.ext
    intro v
    exact (inactive_product (fun y => f (pD y)) (a' _) x (fun y => hpos _) h (v 0)).trans
      (inactive_product (fun y => f (pD y)) (u x _) x (fun y => hpos _) h (v 0)).symm
  · apply at_copy D BL s t f m i x hx hf b hd (u x) _ hW _ hm
    · rw [hw.self_of_nhds h]; exact hb.self_of_nhds
    · rw [hw.self_of_nhds h]; exact ht

#print axioms weighted_germ
#print axioms inactive_product
#print axioms cut_regular
end Knot036.Cutoff
end
