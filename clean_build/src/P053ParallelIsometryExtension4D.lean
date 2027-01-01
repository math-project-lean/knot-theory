import P053ParallelMetricExtension4D
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-! Extend a whole parallel isometry, using one constant change of the
same actual full smooth frame.  This simultaneously preserves linearity,
the inner product, the inverse, every column and every tangent direction.
No independent extensions of individual columns are selected. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 220000
open Set Function Filter
open scoped Topology ContDiff InnerProductSpace
namespace P053.ParallelMetricExtension4D
universe u
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (split : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℂ))

theorem parallel_isometry_extension
    (U : Set (EuclideanSpace ℝ (Fin 4))) (hU : IsOpen U)
    (hconn : IsPreconnected (punctured split U)) (hne : (punctured split U).Nonempty)
    (Γ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] V →L[ℝ] V)
    (hΓ : ∀ z ∈ U, ∀ v a b, inner ℝ (Γ z v a) b + inner ℝ a (Γ z v b) = 0)
    (F : EuclideanSpace ℝ (Fin 4) → V →L[ℝ] V) (hF : ContDiffOn ℝ ∞ F U)
    (J : ∀ z ∈ U, V ≃ₗᵢ[ℝ] V) (hJ : ∀ z (hz : z ∈ U) a, J z hz a = F z a)
    (hPF : ∀ a z, z ∈ U → ∀ v, fderiv ℝ (fun y => F y a) z v + Γ z v (F z a) = 0)
    (G : EuclideanSpace ℝ (Fin 4) → V ≃ₗᵢ[ℝ] V)
    (hG : ContDiffOn ℝ ∞ (fun z => (G z).toContinuousLinearEquiv.toContinuousLinearMap) (punctured split U))
    (hPG : ∀ a z, z ∈ punctured split U → ∀ v,
      fderiv ℝ (fun y => G y a) z v + Γ z v (G z a) = 0) :
    ∃ H : EuclideanSpace ℝ (Fin 4) → V ≃ₗᵢ[ℝ] V,
      ContDiffOn ℝ ∞ (fun z => (H z).toContinuousLinearEquiv.toContinuousLinearMap) U ∧
      ContDiffOn ℝ ∞ (fun z => (H z).symm.toContinuousLinearEquiv.toContinuousLinearMap) U ∧
      (∀ z ∈ punctured split U, H z = G z) ∧
      (∀ a z, z ∈ U → ∀ v, fderiv ℝ (fun y => H y a) z v + Γ z v (H z a) = 0) := by
  classical
  obtain ⟨y,hy⟩ := hne
  let C := (G y).trans (J y hy.1).symm
  let H := fun z => if hz : z ∈ U then C.trans (J z hz) else G y
  have hH (z) (hz : z ∈ U) (a : V) : H z a = F z (C a) := by
    change (if hz : z ∈ U then C.trans (J z hz) else G y) a = _
    rw [dif_pos hz]
    exact hJ z hz (C a)
  have hs : ContDiffOn ℝ ∞ (fun z => (H z).toContinuousLinearEquiv.toContinuousLinearMap) U := by
    have h := hF.clm_comp (contDiffOn_const (c := C.toContinuousLinearEquiv.toContinuousLinearMap))
    apply h.congr
    intro z hz
    apply ContinuousLinearMap.ext
    intro a
    exact hH z hz a
  have hsi : ContDiffOn ℝ ∞ (fun z => (H z).symm.toContinuousLinearEquiv.toContinuousLinearMap) U := by
    intro z hz
    let T := fun z => (H z).toContinuousLinearEquiv.toContinuousLinearMap
    have hi : (T z).IsInvertible := ⟨(H z).toContinuousLinearEquiv,rfl⟩
    have hc := hi.contDiffAt_map_inverse.comp z (hs.contDiffAt (hU.mem_nhds hz))
    have he : (fun z => (T z).inverse) =
        (fun z => (H z).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
      funext z
      exact ContinuousLinearMap.inverse_equiv _
    change ContDiffAt ℝ ∞ (fun z => (T z).inverse) z at hc
    rw [he] at hc
    exact hc.contDiffWithinAt
  refine ⟨H,hs,hsi,?_,?_⟩
  · intro z hz
    apply LinearIsometryEquiv.ext
    intro a
    have hop : IsOpen (punctured split U) :=
      hU.inter (isOpen_ne.preimage split.continuous.snd)
    have he := ParallelMetricField.frame_coordinates_constant
      (punctured split U) hop hconn Γ (fun z hz => hΓ z hz.1)
      F (fun z hz => J z hz.1) (fun z hz => hJ z hz.1)
      (fun b z hz => ((hF.clm_apply (contDiffOn_const (c := b))).contDiffAt
        (hU.mem_nhds hz.1)).differentiableAt (by simp))
      (fun b z hz => hPF b z hz.1)
      (fun z => G z a)
      (fun z hz => ((hG.clm_apply (contDiffOn_const (c := a))).contDiffAt
        (hop.mem_nhds hz)).differentiableAt (by simp))
      (fun z hz => hPG a z hz) z y hz hy
    change (J z hz.1).symm (G z a) = C a at he
    rw [hH z hz.1 a,← hJ z hz.1 (C a),← he,LinearIsometryEquiv.apply_symm_apply]
  · intro a z hz v
    have he : (fun y => H y a) =ᶠ[𝓝 z] (fun y => F y (C a)) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact hH y hy a
    rw [he.fderiv_eq,hH z hz a]
    exact hPF (C a) z hz v

#print axioms parallel_isometry_extension
end P053.ParallelMetricExtension4D
