import KnotHolonomy.ContractRevision20261025.NativeNormalDeterminantDuality
import KnotHolonomy.ContractRevision20261025.NativePaperPhysicalDictionary

/-! Actual normalized native first-line and determinant-dual frame values. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold ComplexConjugate
namespace KnotHolonomy.ContractRevision20261025.NativeNormalFrameValues
open NativeNormalDeterminantDuality

theorem exists_normalized_eigenpair {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (P : V →L[ℂ] V) (D : V [⋀^Fin 2]→L[ℂ] ℂ)
    (hV : Module.finrank ℂ V = 2)
    (hP : ∀ v, P (P v) = P v)
    (hH : ∀ v w, inner ℂ (P v) w = inner ℂ v (P w))
    (hR : Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1)
    (hD : ∀ v w, ‖D ![v,w]‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖inner ℂ v w‖ ^ 2) :
    ∃ v w : V, P v = v ∧ P w = 0 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      inner ℂ v w = 0 ∧ D ![v,w] = 1 := by
  have hpos : 0 < Module.finrank ℂ (LinearMap.range P.toLinearMap) := by rw [hR]; norm_num
  obtain ⟨v0,hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hn0 : ‖v0‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  let v : LinearMap.range P.toLinearMap := (‖v0‖ : ℂ)⁻¹ • v0
  have hv : ‖v‖ = 1 := by
    simp only [v, norm_smul, norm_inv, Complex.norm_real, norm_norm]
    exact inv_mul_cancel₀ hn0
  let e := determinantKernelEquiv P D hV hP hH hR hD
  let w : LinearMap.ker P.toLinearMap := e.symm (innerSL ℂ v)
  have hdet : D ![(v : V),(w : V)] = 1 := by
    have h := congrArg (fun f : LinearMap.range P.toLinearMap →L[ℂ] ℂ => f v)
      (e.apply_symm_apply (innerSL ℂ v))
    change determinantKernelEquiv P D hV hP hH hR hD w v = inner ℂ v v at h
    rw [determinantKernelEquiv_apply] at h
    rw [h, inner_self_eq_norm_sq_to_K, hv]
    norm_num
  have hfix : P (v : V) = (v : V) := by
    obtain ⟨x,hx⟩ := v.property
    change P x = (v : V) at hx
    rw [← hx]
    exact hP x
  have horth : inner ℂ (v : V) (w : V) = 0 := by
    calc
      inner ℂ (v : V) (w : V) = inner ℂ (P v) (w : V) := by rw [hfix]
      _ = inner ℂ (v : V) (P w) := hH v w
      _ = 0 := by rw [show P (w : V) = 0 from w.property]; exact inner_zero_right _
  have hw : ‖(w : V)‖ = 1 := by
    have h := hD (v : V) (w : V)
    have hv' : ‖(v : V)‖ = 1 := hv
    rw [hdet, norm_one, one_pow, hv', one_pow, one_mul, horth, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at h
    nlinarith [norm_nonneg (w : V)]
  exact ⟨v,w,hfix,w.property,hv,hw,horth,hdet⟩

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDNormalConventions
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem original_normalized_eigenpair (q : S.normalReduction.neighborhood) :
    letI := S.completion.ambientCharts
    ∃ v w : S.bundle.AmbientFiber q.val,
      S.normalReduction.projection q v = v ∧ S.normalReduction.projection q w = 0 ∧
      ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ inner ℂ v w = 0 ∧
      S.bundle.bundle.determinant q.val ![v,w] = 1 := by
  letI := S.completion.ambientCharts
  letI : FiniteDimensional ℂ (S.bundle.AmbientFiber q.val) :=
    VectorBundle.finiteDimensional ℂ ASDSectors.SU2Model S.bundle.AmbientFiber q.val
  exact exists_normalized_eigenpair (S.normalReduction.projection q)
    (S.bundle.bundle.determinant q.val) (actualAmbientFiber_finrank S q.val)
    (S.normalReduction.idempotent q) (S.normalReduction.hermitian q)
    (S.normalReduction.rank_one q) (S.bundle.bundle.determinant_normalized q.val)

/-- Actual global smooth sections attain the normalized native eigenpair at
the specified ambient point. No neighborhood frame is asserted by this lemma. -/
theorem original_smooth_pair_values (q : S.normalReduction.neighborhood) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.bundle.bundle.normedFiber
    letI := S.bundle.bundle.totalTopology
    letI := S.bundle.bundle.fiberBundle
    letI := S.bundle.bundle.realVectorBundle
    letI := S.bundle.bundle.smoothVectorBundle
    letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
      (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
    ∃ s t : ∀ p : Completion.Ambient d, S.bundle.AmbientFiber p,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
        (fun p => (⟨p,s p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) ∧
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
        (fun p => (⟨p,t p⟩ : TotalSpace ASDSectors.SU2Model S.bundle.AmbientFiber)) ∧
      S.normalReduction.projection q (s q.val) = s q.val ∧
      S.normalReduction.projection q (t q.val) = 0 ∧
      ‖s q.val‖ = 1 ∧ ‖t q.val‖ = 1 ∧ inner ℂ (s q.val) (t q.val) = 0 ∧
      S.bundle.bundle.determinant q.val ![s q.val,t q.val] = 1 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.bundle.bundle.normedFiber
  letI := S.bundle.bundle.totalTopology
  letI := S.bundle.bundle.fiberBundle
  letI := S.bundle.bundle.realVectorBundle
  letI := S.bundle.bundle.smoothVectorBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := ASDSectors.SU2Model) (E := S.bundle.AmbientFiber)
  letI := S.completion.ambientT2
  obtain ⟨v,w,hPv,hPw,hv,hw,hvw,hdet⟩ := original_normalized_eigenpair S q
  obtain ⟨s,hs,hsv⟩ :=
    KnotHolonomy.ContractRevision20261024.NativeCovariantLocalization.exists_smooth_section_value
      (𝓡 4) (F := ASDSectors.SU2Model) (V := S.bundle.AmbientFiber) v
  obtain ⟨t,ht,htw⟩ :=
    KnotHolonomy.ContractRevision20261024.NativeCovariantLocalization.exists_smooth_section_value
      (𝓡 4) (F := ASDSectors.SU2Model) (V := S.bundle.AmbientFiber) w
  refine ⟨s,t,hs,ht,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hsv] using hPv
  · simpa only [htw] using hPw
  · simpa only [hsv] using hv
  · simpa only [htw] using hw
  · simpa only [hsv,htw] using hvw
  · simpa only [hsv,htw] using hdet

end KnotHolonomy.ContractRevision20261025.NativeNormalFrameValues
