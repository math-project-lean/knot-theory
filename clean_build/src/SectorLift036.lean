import ClosedLift036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus


open SC01 Manifold
open scoped Manifold
universe u v w
local notation "eu" => 𝓘(ℝ,Plane)
local notation "hc" => modelWithCornersEuclideanHalfSpace 4
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold hc ∞ M] [T2Space M]

variable {N : Type v} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold (eu) ∞ N]
  {k : ℕ}
local notation "HFm" => (fun r => ↥(NativeSmooth (M:=M) hc r))
local notation "PB" => nativeSmoothPullback
local notation "dr" => nativeD

theorem lift_sector (j : N → M) (hj : ContMDiff (eu) hc ∞ j)
    (hr : ∀ K : Set N, IsCompact K → ∃ F : M → N, ContMDiff hc (eu) ∞ F ∧
      ∀ q ∈ K, F ∘ j =ᶠ[𝓝 q] id)
    (T : M → M) (R : N → N) (ht : ContMDiff hc hc ∞ T)
    (ht' : ContMDiff (eu) (eu) ∞ R)
    (hcom : T ∘ j = j ∘ R)
    (n : ℕ) (hn : 0 < n) (hp : T^[n] = id) (z : ℂ) (hz : z ^ n = 1)
    (a : NForm N k) (ha : dr (eu) k a = 0) (he : PB (eu) (eu) ht' k a = z • a)
    (K : Set N) (hK : IsCompact K) :
    ∃ b : HFm k, dr hc k b = 0 ∧ PB hc hc ht k b = z • b ∧
      ∀ q ∈ K, (PB hc (eu) hj k b).val q = a.val q := by
  let L := ⋃ i ∈ Finset.range n, R^[i] '' K
  have hL : IsCompact L := (Finset.range n).isCompact_biUnion fun i _ =>
    hK.image (ht'.continuous.iterate i)
  obtain ⟨b,hb,hmatch⟩ := lift_closed j hj hr a ha L hL
  let U : Submodule ℂ (HFm k) :=
    { carrier := { c | dr hc k c = 0 ∧ ∀ q ∈ K, (PB hc (eu) hj k c).val q = 0 }
      zero_mem' := ⟨map_zero _,fun q _ => by rw [map_zero]; rfl⟩
      add_mem' := by
        intro c d h g
        refine ⟨by rw [map_add,h.1,g.1,zero_add],?_⟩
        intro q hq
        rw [map_add]
        exact (congrArg₂ (· + ·) (h.2 q hq) (g.2 q hq)).trans (zero_add _)
      smul_mem' := by
        intro r c h
        refine ⟨by rw [map_smul,h.1,smul_zero],?_⟩
        intro q hq
        rw [map_smul]
        change r • (PB hc (eu) hj k c).val q = 0
        rw [h.2 q hq]
        apply ContinuousAlternatingMap.ext
        intro v
        change r • (0 : ℂ) = 0
        exact smul_zero r }
  have hpow : ∀ i, (PB (eu) (eu) ht' k ^ i) a = z ^ i • a := by
    intro i
    induction i with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ i ih =>
      rw [pow_succ',pow_succ]
      change PB (eu) (eu) ht' k ((PB (eu) (eu) ht' k ^ i) a) = _
      rw [ih,map_smul,he,smul_smul]
  have hd (i) : T^[i] ∘ j = j ∘ R^[i] := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ',Function.iterate_succ',Function.comp_assoc,ih,
        ← Function.comp_assoc,hcom,Function.comp_assoc]
  have hb' (i) (hi : i < n) : (PB hc hc ht k ^ i) b - z ^ i • b ∈ U := by
    rw [Knot036Recovered.iterate]
    refine ⟨?_,?_⟩
    · refine (map_sub (dr hc k) (PB hc hc (ht.iterate i) k b) ((z ^ i) • b)).trans ?_
      apply sub_eq_zero.mpr
      rw [map_smul,← LinearMap.comp_apply,nativeD_pullback,LinearMap.comp_apply,hb,map_zero,smul_zero]
    intro q hq
    have hmem (l) (hl : l < n) : R^[l] q ∈ L := mem_iUnion₂.mpr
      ⟨l,Finset.mem_range.mpr hl,q,hq,rfl⟩
    have hqq : q ∈ L := hmem 0 hn
    have he1 := map_sub (PB hc (eu) hj k) (PB hc hc (ht.iterate i) k b) ((z ^ i) • b)
    rw [map_smul] at he1
    refine (congrArg (fun y : NForm N k => y.val q) he1).trans ?_
    change (PB hc (eu) hj k (PB hc hc (ht.iterate i) k b)).val q - (z ^ i • (PB hc (eu) hj k b)).val q = 0
    apply sub_eq_zero.mpr
    rw [← LinearMap.comp_apply,Knot036Recovered.comp]
    have hpow' := hpow i
    rw [Knot036Recovered.iterate] at hpow'
    have hcom' : PB hc (eu) ((ht.iterate i).comp hj) k =
        PB (eu) (eu) (ht'.iterate i) k ∘ₗ PB hc (eu) hj k := by
      rw [Knot036Recovered.comp]
      have hpb {r s : N → M} (hr : ContMDiff (eu) hc ∞ r) (hs : ContMDiff (eu) hc ∞ s) (e : r = s) : PB hc (eu) hr k = PB hc (eu) hs k := by
        subst s
        rfl
      exact hpb _ _ (hd i)
    rw [hcom', LinearMap.comp_apply]
    have hm := hmatch _ (hmem i hi)
    have heq : (PB (eu) (eu) (ht'.iterate i) k (PB hc (eu) hj k b)).val q =
        (PB (eu) (eu) (ht'.iterate i) k a).val q :=
      congrArg (fun w => w.compContinuousLinearMap (mfderiv (eu) (eu) R^[i] q)) hm
    rw [heq,hpow']
    exact congrArg ((z ^ i) • ·) (hmatch q hqq).symm
  obtain ⟨c,hc',hcb⟩ := cyclic_project (PB hc hc ht k) n hn z hz
    (fun u => by rw [Knot036Recovered.period hc ht n hp]; rfl) b U hb'
  refine ⟨c, ?_, hc', ?_⟩
  · have h := hcb.1
    rw [map_sub,hb] at h
    exact sub_eq_zero.mp h
  intro q hq
  have hqq : q ∈ L := mem_iUnion₂.mpr ⟨0,Finset.mem_range.mpr hn,q,hq,rfl⟩
  have h := hcb.2 q hq
  erw [map_sub] at h
  exact (sub_eq_zero.mp (show (PB hc (eu) hj k c).val q -
    (PB hc (eu) hj k b).val q = 0 from h)).trans (hmatch q hqq)

#print axioms lift_sector
end Knot036.Tail
end
