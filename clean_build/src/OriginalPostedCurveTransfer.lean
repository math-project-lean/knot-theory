import IsolatedHistoricalOverlapReceiver
import Reparam710TimedLengthEquality
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
variable {C R X : Type*} [TopologicalSpace C] [ChartedSpace (Model 4) C]
  [TopologicalSpace R] [ChartedSpace (Model 4) R]
  [TopologicalSpace X] [ChartedSpace (Model 4) X]
theorem originalPostedCurve_regularity
    (eC : PartialDiffeomorph (𝓡 4) (𝓡 4) C X ∞)
    (eR : PartialDiffeomorph (𝓡 4) (𝓡 4) R X ∞)
    (cs : ∀ q,q∈eC.source) (rs : ∀ q,q∈eR.source)
    (c : ℝ → C) (r : ℝ → R) (post : ∀ t,eC (c t)=eR (r t)) (t : ℝ)
    (hc : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 c t) :
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 r t := by
  have csm := ((eC.contMDiffOn_toFun _ (cs (c t))).contMDiffAt (eC.open_source.mem_nhds (cs (c t)))).of_le (by simp : (1:ℕ∞ω)≤∞)
  have tar : eC (c t)∈eR.target := by rw [post]; exact eR.map_source (rs (r t))
  have rsm := ((eR.contMDiffOn_invFun _ tar).contMDiffAt (eR.open_target.mem_nhds tar)).of_le (by simp : (1:ℕ∞ω)≤∞)
  have eq : r=eR.symm ∘ ((eC : C → X) ∘ c) := by
    funext u
    change r u=eR.symm (eC (c u))
    rw [post]
    exact (eR.left_inv (rs (r u))).symm
  rw [eq]
  exact rsm.comp t (csm.comp t hc)

theorem originalPostedCurve_speed_pullback
    (e : PartialDiffeomorph (𝓡 4) (𝓡 4) C X ∞) (src : ∀ q,q∈e.source)
    (G : C → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (H : X → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (pull : ∀ q u v,H (e q) (mfderiv (𝓡 4) (𝓡 4) e q u) (mfderiv (𝓡 4) (𝓡 4) e q v)=G q u v)
    (c : ℝ → C) (t : ℝ) (hc : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 c t) :
    ambientSpeed (𝓡 4) H ((e : C → X) ∘ c) t=ambientSpeed (𝓡 4) G c t := by
  have sm := (e.contMDiffOn_toFun _ (src (c t))).contMDiffAt (e.open_source.mem_nhds (src (c t)))
  have D := mfderiv_comp t (sm.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  have D1 := congrArg (fun L => L (1:ℝ)) D
  dsimp only [ambientSpeed,ambientVelocity]
  change Real.sqrt (H (e (c t)) _ _)=Real.sqrt (G (c t) _ _)
  rw [D1]
  exact congrArg Real.sqrt (pull _ _ _)

theorem originalPostedCurve_sameLength
    (eC : PartialDiffeomorph (𝓡 4) (𝓡 4) C X ∞)
    (eR : PartialDiffeomorph (𝓡 4) (𝓡 4) R X ∞)
    (cs : ∀ q,q∈eC.source) (rs : ∀ q,q∈eR.source)
    (GC : C → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (GR : R → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (GX : X → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (cp : ∀ q u v,GX (eC q) (mfderiv (𝓡 4) (𝓡 4) eC q u) (mfderiv (𝓡 4) (𝓡 4) eC q v)=GC q u v)
    (rp : ∀ q u v,GX (eR q) (mfderiv (𝓡 4) (𝓡 4) eR q u) (mfderiv (𝓡 4) (𝓡 4) eR q v)=GR q u v)
    (c : ℝ → C) (r : ℝ → R) (post : ∀ t,eC (c t)=eR (r t))
    (reg : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 c t) :
    (∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 r t) ∧
    (∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) GC c t) =
      ∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) GR r t := by
  have rr := fun t ht => originalPostedCurve_regularity eC eR cs rs c r post t (reg t ht)
  refine ⟨rr,?_⟩
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have eq : (eC : C → X) ∘ c=(eR : R → X) ∘ r := funext post
  rw [←originalPostedCurve_speed_pullback eC cs GC GX cp c t (reg t ht),eq]
  exact originalPostedCurve_speed_pullback eR rs GR GX rp r t (rr t ht)
#print axioms originalPostedCurve_regularity
#print axioms originalPostedCurve_sameLength
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
