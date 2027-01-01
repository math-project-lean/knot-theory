import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20LoopGenerators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open KnotHolonomy.Handoff20261011 IntegralSingularLoopClass
open KnotHolonomy.Family.KnotBoundaryTorus
open DifferentialGeometry.Topology

def firstAxis : C(Circle,TorusSource) := ⟨fun z => (z,1),continuous_id.prodMk continuous_const⟩

theorem actual_product_loop_split (anchor : Circle) (γ : Path (anchor,(1:Circle)) (anchor,1)) :
    loopClassZ γ =
      integralSingularHomologyMap 1 firstAxis (loopClassZ (γ.map continuous_fst)) +
      integralSingularHomologyMap 1 (meridianCircle anchor) (loopClassZ (γ.map continuous_snd)) := by
  let p := γ.map continuous_fst
  let q := γ.map continuous_snd
  have he : ((p.prod (Path.refl (1:Circle))).trans ((Path.refl anchor).prod q)) =
      (p.trans (Path.refl anchor)).prod ((Path.refl (1:Circle)).trans q) := by
    apply Path.ext
    funext t
    by_cases ht : (t:ℝ) ≤ (2:ℝ)⁻¹ <;> simp [Path.trans_apply,Path.prod,ht]
  have hγ : p.prod q=γ := by
    apply Path.ext
    funext t
    exact Prod.eta (γ t)
  have h := Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl p) (Path.Homotopy.reflTrans q)
  rw [← he,hγ] at h
  have hc := loopClassZ_homotopy h
  have hsum := loopClassZ_trans (p.prod (Path.refl (1:Circle))) ((Path.refl anchor).prod q)
  have hp := loopClassZ_map firstAxis p
  have hq := loopClassZ_map (meridianCircle anchor) q
  change integralSingularHomologyMap 1 firstAxis (loopClassZ p)=loopClassZ (p.prod (Path.refl (1:Circle))) at hp
  change integralSingularHomologyMap 1 (meridianCircle anchor) (loopClassZ q)=loopClassZ ((Path.refl anchor).prod q) at hq
  exact hc.symm.trans (hsum.trans (congrArg₂ (fun a b => a+b) hp.symm hq.symm))

theorem actual_torus_H1_split (anchor : Circle) (z : H1 TorusSource) :
    z = integralSingularHomologyMap 1 firstAxis (integralSingularHomologyMap 1 torusFst z) +
      integralSingularHomologyMap 1 (meridianCircle anchor) (integralSingularHomologyMap 1 torusSnd z) := by
  obtain ⟨γ,rfl⟩ := actual_loopClass_surjective (anchor,(1:Circle)) z
  have hp := loopClassZ_map torusFst γ
  have hq := loopClassZ_map torusSnd γ
  change integralSingularHomologyMap 1 torusFst (loopClassZ γ)=loopClassZ (γ.map continuous_fst) at hp
  change integralSingularHomologyMap 1 torusSnd (loopClassZ γ)=loopClassZ (γ.map continuous_snd) at hq
  rw [hp,hq]
  exact actual_product_loop_split anchor γ

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.actual_product_loop_split
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.actual_torus_H1_split
