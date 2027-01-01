import KnotHolonomy.ContractRevision20261109.SourceNativeAngleCovering
import Mathlib.Topology.Homotopy.Lifting

/-! A single smooth branch of the SAME radius-preserving q_n on the
positive first-coordinate half-plane. The continuous branch is supplied
by actual covering homotopy lifting of the straight contraction; its
smoothness follows from the existing actual off-axis inverse charts.
No root, winding divisibility, or smoothness of q_n at zero is input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff unitInterval

namespace KnotHolonomy.ContractRevision20261110.SourceNativeHalfPlaneRoot
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109
open SourceNativeAngleCovering SourceNativeAngleCoverTopology SourceActualCapNativeLocalRoot

def positiveNativeHalfPlane : TopologicalSpace.Opens E2 where
  carrier := {v | 0<v 0}
  is_open' := isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous

def positiveNativeOne : PuncturedNativeNormal :=
  ⟨EuclideanSpace.basisFun (Fin 2) ℝ 0,by
    intro h
    have he := congrArg (fun v : E2 => v 0) h
    simpa [EuclideanSpace.basisFun_apply] using he⟩

theorem positiveNativeStraight_positive (t : I) (v : positiveNativeHalfPlane) :
    0 < ((1-(t : ℝ)) • positiveNativeOne.val + (t : ℝ) • v.val) 0 := by
  have hv : 0 < v.val 0 := v.property
  have h : 0 < 1-(t : ℝ)+(t : ℝ)*v.val 0 := by
    by_cases ht : 0<(t : ℝ)
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos ht hv)
    · have hz : (t : ℝ)=0 := le_antisymm (not_lt.mp ht) t.property.1
      simp [hz]
  simpa [positiveNativeOne,EuclideanSpace.basisFun_apply] using h

def positiveNativeStraight : C(I × positiveNativeHalfPlane,PuncturedNativeNormal) where
  toFun q := ⟨(1-(q.1 : ℝ)) • positiveNativeOne.val + (q.1 : ℝ) • q.2.val,by
    intro hz
    have hp := positiveNativeStraight_positive q.1 q.2
    rw [hz] at hp
    simpa using hp⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd))

theorem positiveNativeStraight_zero (v : positiveNativeHalfPlane) :
    positiveNativeStraight (0,v)=positiveNativeOne := by
  apply Subtype.ext
  simp [positiveNativeStraight]

theorem positiveNativeStraight_one (v : positiveNativeHalfPlane) :
    (positiveNativeStraight (1,v)).val=v.val := by
  simp [positiveNativeStraight]

def positiveNativeInitial (n : ℕ) (hn : 0<n) : PuncturedNativeNormal :=
  Classical.choose (actualPuncturedNormalCover_surjective n hn positiveNativeOne)

theorem positiveNativeInitial_cover (n : ℕ) (hn : 0<n) :
    actualPuncturedNormalCover n (positiveNativeInitial n hn)=positiveNativeOne :=
  Classical.choose_spec (actualPuncturedNormalCover_surjective n hn positiveNativeOne)

def positiveNativeInitialMap (n : ℕ) (hn : 0<n) : C(positiveNativeHalfPlane,PuncturedNativeNormal) :=
  ContinuousMap.const _ (positiveNativeInitial n hn)

theorem positiveNativeInitial_lifts (n : ℕ) (hn : 0<n) (v : positiveNativeHalfPlane) :
    positiveNativeStraight (0,v)=actualPuncturedNormalCover n (positiveNativeInitialMap n hn v) := by
  rw [positiveNativeStraight_zero]
  exact (positiveNativeInitial_cover n hn).symm

def positiveNativeRootHomotopy (n : ℕ) (hn : 0<n) :
    C(I × positiveNativeHalfPlane,PuncturedNativeNormal) :=
  (actualPuncturedNormalCover_isCoveringMap n hn).liftHomotopy
    positiveNativeStraight (positiveNativeInitialMap n hn) (positiveNativeInitial_lifts n hn)

theorem positiveNativeRootHomotopy_cover (n : ℕ) (hn : 0<n)
    (q : I × positiveNativeHalfPlane) :
    actualPuncturedNormalCover n (positiveNativeRootHomotopy n hn q)=positiveNativeStraight q :=
  congr_fun ((actualPuncturedNormalCover_isCoveringMap n hn).liftHomotopy_lifts
    positiveNativeStraight (positiveNativeInitialMap n hn) (positiveNativeInitial_lifts n hn)) q

def positiveNativeRoot (n : ℕ) (hn : 0<n) (v : positiveNativeHalfPlane) : E2 :=
  (positiveNativeRootHomotopy n hn (1,v)).val

theorem positiveNativeRoot_continuous (n : ℕ) (hn : 0<n) : Continuous (positiveNativeRoot n hn) :=
  continuous_subtype_val.comp ((positiveNativeRootHomotopy n hn).continuous.comp
    (continuous_const.prodMk continuous_id))

theorem positiveNativeRoot_ne_zero (n : ℕ) (hn : 0<n) (v : positiveNativeHalfPlane) :
    positiveNativeRoot n hn v≠0 := (positiveNativeRootHomotopy n hn (1,v)).property

theorem positiveNativeRoot_cover (n : ℕ) (hn : 0<n) (v : positiveNativeHalfPlane) :
    coverMap n (positiveNativeRoot n hn v)=v.val := by
  have h := congrArg Subtype.val (positiveNativeRootHomotopy_cover n hn (1,v))
  exact h.trans (positiveNativeStraight_one v)

theorem positiveNativeRoot_norm (n : ℕ) (hn : 0<n) (v : positiveNativeHalfPlane) :
    ‖positiveNativeRoot n hn v‖=‖v.val‖ := by
  rw [← coverMap_norm n (positiveNativeRoot n hn v),positiveNativeRoot_cover]

theorem positiveNativeRoot_smooth (n : ℕ) (hn : 0<n) :
    ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ (positiveNativeRoot n hn) := by
  intro v
  obtain ⟨e,hev,heq⟩ := actualAngleCover_exists_local_inverse n hn.ne'
    (positiveNativeRoot n hn v) (positiveNativeRoot_ne_zero n hn v)
  have htarget : v.val∈e.target := by
    rw [← positiveNativeRoot_cover n hn v,heq _ hev]
    exact e.map_source hev
  have hnear : ∀ᶠ w in 𝓝 v, positiveNativeRoot n hn w∈e.source :=
    (positiveNativeRoot_continuous n hn).continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds hev)
  have hsame : positiveNativeRoot n hn =ᶠ[𝓝 v]
      (fun w : positiveNativeHalfPlane => e.symm w.val) := by
    filter_upwards [hnear] with w hw
    calc
      positiveNativeRoot n hn w = e.symm (e (positiveNativeRoot n hn w)) := (e.left_inv hw).symm
      _ = e.symm w.val := by rw [← heq _ hw,positiveNativeRoot_cover]
  have hs : ContMDiffAt 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞
      (fun w : positiveNativeHalfPlane => e.symm w.val) v :=
    ((e.contMDiffOn_invFun v.val htarget).contMDiffAt (e.open_target.mem_nhds htarget)).comp v
      (contMDiff_subtype_val (U := positiveNativeHalfPlane) (n := ∞) v)
  exact hs.congr_of_eventuallyEq hsame

end KnotHolonomy.ContractRevision20261110.SourceNativeHalfPlaneRoot
