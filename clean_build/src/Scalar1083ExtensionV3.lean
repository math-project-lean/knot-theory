import Mathlib.Geometry.Manifold.PartitionOfUnity
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContDiff
namespace GC10Shared1083
variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
def zeroExtension (U:Set X) (r c:X→ℝ) : X→ℝ := by
 classical
 exact fun q=>if q∈U then r q*c q else 0

omit [TopologicalSpace X] in
theorem inside (U:Set X) (r c:X→ℝ) (q:X) (h:q∈U) :
 zeroExtension U r c q=r q*c q :=by
 classical
 simp [zeroExtension,h]
omit [TopologicalSpace X] in
theorem outside (U:Set X) (r c:X→ℝ) (q:X) (h:q∉U) :
 zeroExtension U r c q=0 :=by
 classical
 simp [zeroExtension,h]
omit [TopologicalSpace X] in
theorem off_compact (U K:Set X) (r c:X→ℝ)
 (hc:∀q∈U,q∉K→c q=0) (q:X) (hq:q∉K) : zeroExtension U r c q=0 :=by
 classical
 by_cases hu:q∈U
 · rw [inside U r c q hu,hc q hu hq,mul_zero]
 · exact outside U r c q hu

theorem smooth_pullback (U K:Set X) (uo:IsOpen U) (kc:IsClosed K) (ku:K⊆U)
 (r c:X→ℝ) (hc:∀q∈U,q∉K→c q=0)
 (p:E→X) (D:Set E) (do_:IsOpen D) (pc:ContinuousOn p D)
 (rs:ContDiffOn ℝ ∞ (r∘p) D)
 (cs:ContDiffOn ℝ ∞ (c∘p) (D∩p⁻¹' U)) :
 ContDiffOn ℝ ∞ (zeroExtension U r c∘p) D :=by
 intro z hz
 have pat:ContinuousAt p z:=pc.continuousAt (do_.mem_nhds hz)
 by_cases hu:p z∈U
 · have en:∀ᶠ y in 𝓝 z,p y∈U:=pat (uo.mem_nhds hu)
   have nh:D∩p⁻¹' U∈𝓝 z:=Filter.inter_mem (do_.mem_nhds hz) en
   have sm:ContDiffAt ℝ ∞ (fun y=>(r∘p) y*(c∘p) y) z:=
    (rs.contDiffAt (do_.mem_nhds hz)).mul (cs.contDiffAt nh)
   apply (sm.congr_of_eventuallyEq ?_).contDiffWithinAt
   filter_upwards [en] with y hy
   exact inside U r c (p y) hy
 · have hk:p z∉K:=fun h=>hu (ku h)
   have en:∀ᶠ y in 𝓝 z,p y∉K:=pat (kc.isOpen_compl.mem_nhds hk)
   have sm:ContDiffAt ℝ ∞ (fun _ : E=> (0:ℝ)) z:=contDiffAt_const
   apply (sm.congr_of_eventuallyEq ?_).contDiffWithinAt
   filter_upwards [en] with y hy
   exact off_compact U K r c hc (p y) hy

theorem support_subset (U K:Set X) (r c:X→ℝ) (kc:IsClosed K)
 (hc:∀q∈U,q∉K→c q=0) : tsupport (zeroExtension U r c)⊆K∩tsupport r :=by
 apply closure_minimal
 · intro q hq
   refine ⟨?_,subset_closure ?_⟩
   · by_contra h; exact hq (off_compact U K r c hc q h)
   · intro hr
     by_cases hu:q∈U
     · exact hq ((inside U r c q hu).trans (by rw [hr,zero_mul]))
     · exact hq (outside U r c q hu)
 · exact kc.inter isClosed_closure
#print axioms smooth_pullback
#print axioms support_subset
end GC10Shared1083
