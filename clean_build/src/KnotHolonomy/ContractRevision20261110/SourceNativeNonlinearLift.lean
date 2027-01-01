import KnotHolonomy.ContractRevision20261110.SourceNativeComplexRoot

/-! An explicit normal lift through the SAME radius-preserving q_n.
The coefficient preimage is fixed before all domain variables. Its exact
projection, radius and punctured smoothness are proved from the positive
ratio; actual original-S supplies of that ratio are separate callers. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceNativeNonlinearLift
open SourceNativeComplexCover SourceNativeComplexRoot

def nativeCoefficientRoot (n : ℕ) (hn : 0<n) (a : ℂ) : ℂ :=
  Classical.choose (nativeComplexCover_surjective n hn a)

theorem nativeCoefficientRoot_cover (n : ℕ) (hn : 0<n) (a : ℂ) :
    nativeComplexCover n (nativeCoefficientRoot n hn a)=a :=
  Classical.choose_spec (nativeComplexCover_surjective n hn a)

theorem nativeCoefficientRoot_ne_zero (n : ℕ) (hn : 0<n) (a : ℂ) (ha : a≠0) :
    nativeCoefficientRoot n hn a≠0 := by
  intro h
  apply ha
  rw [←nativeCoefficientRoot_cover n hn a,h,nativeComplexCover_zero]

variable {X : Type*}

def normalLiftRatio (n : ℕ) (a : ℂ) (f : X × ℂ → ℂ) (q : X × ℂ) : ℂ :=
  f (q.1,nativeComplexCover n q.2)/(a*nativeComplexCover n q.2)

def normalLift (n : ℕ) (hn : 0<n) (a : ℂ) (f : X × ℂ → ℂ) (q : X × ℂ) : ℂ :=
  nativeCoefficientRoot n hn a*q.2*
    positiveComplexTotalRoot n hn (normalLiftRatio n a f q)

theorem normalLift_axis (n : ℕ) (hn : 0<n) (a : ℂ) (f : X × ℂ → ℂ) (u : X) :
    normalLift n hn a f (u,0)=0 := by simp only [normalLift,mul_zero,zero_mul]

theorem normalLift_ne_zero (n : ℕ) (hn : 0<n) (a : ℂ) (ha : a≠0)
    (f : X × ℂ → ℂ) (q : X × ℂ) (hq : q.2≠0) :
    normalLift n hn a f q≠0 :=
  mul_ne_zero (mul_ne_zero (nativeCoefficientRoot_ne_zero n hn a ha) hq)
    (positiveComplexRoot_ne_zero n hn _)

theorem normalLift_cover_of_ratio_pos (n : ℕ) (hn : 0<n)
    (a : ℂ) (ha : a≠0) (f : X × ℂ → ℂ) (q : X × ℂ)
    (hq : q.2≠0) (hR : 0<(normalLiftRatio n a f q).re) :
    nativeComplexCover n (normalLift n hn a f q)=f (q.1,nativeComplexCover n q.2) := by
  rw [normalLift,nativeComplexCover_mul,nativeComplexCover_mul,
    nativeCoefficientRoot_cover,positiveComplexTotalRoot_cover n hn _ hR,normalLiftRatio]
  have hden : a*nativeComplexCover n q.2≠0 := mul_ne_zero ha (nativeComplexCover_ne_zero n hq)
  field_simp [ha,nativeComplexCover_ne_zero n hq]

theorem normalLift_norm_of_ratio_pos (n : ℕ) (hn : 0<n)
    (a : ℂ) (ha : a≠0) (f : X × ℂ → ℂ) (q : X × ℂ)
    (hq : q.2≠0) (hR : 0<(normalLiftRatio n a f q).re) :
    ‖normalLift n hn a f q‖=‖f (q.1,nativeComplexCover n q.2)‖ := by
  rw [←nativeComplexCover_norm n (normalLift n hn a f q),
    normalLift_cover_of_ratio_pos n hn a ha f q hq hR]

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem normalLiftRatio_smoothAt (n : ℕ) (a : ℂ) (ha : a≠0)
    (f : X × ℂ → ℂ) (q : X × ℂ) (hq : q.2≠0)
    (hf : ContDiffAt ℝ ∞ f (q.1,nativeComplexCover n q.2)) :
    ContDiffAt ℝ ∞ (normalLiftRatio n a f) q := by
  have hQ : ContDiffAt ℝ ∞ (fun p : X × ℂ => nativeComplexCover n p.2) q :=
    (nativeComplexCover_smoothAt n hq).comp q contDiffAt_snd
  have hN : ContDiffAt ℝ ∞ (fun p : X × ℂ => f (p.1,nativeComplexCover n p.2)) q :=
    hf.comp q (contDiffAt_fst.prodMk hQ)
  have hD : ContDiffAt ℝ ∞ (fun p : X × ℂ => a*nativeComplexCover n p.2) q :=
    contDiffAt_const.mul hQ
  have hI : ContDiffAt ℝ ∞ (fun p : X × ℂ => (a*nativeComplexCover n p.2)⁻¹) q :=
    hD.fun_inv (mul_ne_zero ha (nativeComplexCover_ne_zero n hq))
  change ContDiffAt ℝ ∞
    (fun p : X × ℂ => f (p.1,nativeComplexCover n p.2)/(a*nativeComplexCover n p.2)) q
  simp only [div_eq_mul_inv]
  exact hN.mul hI

theorem normalLift_smoothAt (n : ℕ) (hn : 0<n)
    (a : ℂ) (ha : a≠0) (f : X × ℂ → ℂ) (q : X × ℂ) (hq : q.2≠0)
    (hf : ContDiffAt ℝ ∞ f (q.1,nativeComplexCover n q.2))
    (hR : 0<(normalLiftRatio n a f q).re) :
    ContDiffAt ℝ ∞ (normalLift n hn a f) q :=
  (contDiffAt_const.mul contDiffAt_snd).mul
    ((positiveComplexTotalRoot_smoothAt n hn _ hR).comp q
      (normalLiftRatio_smoothAt n a ha f q hq hf))

theorem normalLift_continuousAt_axis_of_norm (n : ℕ) (hn : 0<n)
    (a : ℂ) (f : X × ℂ → ℂ) (u : X) (U : Set (X × ℂ)) (hU : U∈𝓝 (u,0))
    (hf : ContinuousAt f (u,0)) (hfzero : f (u,0)=0)
    (hNorm : ∀ q∈U, ‖normalLift n hn a f q‖=‖f (q.1,nativeComplexCover n q.2)‖) :
    ContinuousAt (normalLift n hn a f) (u,0) := by
  have hf' : ContinuousAt f ((u,(0 : ℂ)).1,nativeComplexCover n (u,(0 : ℂ)).2) := by
    simpa only [nativeComplexCover_zero] using hf
  have hc : ContinuousAt (fun q : X × ℂ => f (q.1,nativeComplexCover n q.2)) (u,0) :=
    ContinuousAt.comp (g := f) (f := fun q : X × ℂ => (q.1,nativeComplexCover n q.2))
      (x := (u,0)) hf'
      (continuousAt_fst.prodMk ((nativeComplexCover_continuous n).continuousAt.comp continuousAt_snd))
  have hlim : Tendsto (fun q : X × ℂ => ‖f (q.1,nativeComplexCover n q.2)‖)
      (𝓝 (u,0)) (𝓝 (0 : ℝ)) := by
    simpa only [ContinuousAt,nativeComplexCover_zero,hfzero,norm_zero] using hc.norm
  have he : (fun q => ‖f (q.1,nativeComplexCover n q.2)‖)=ᶠ[𝓝 (u,0)]
      (fun q => ‖normalLift n hn a f q‖) := by
    filter_upwards [hU] with q hq
    exact (hNorm q hq).symm
  change Tendsto (normalLift n hn a f) (𝓝 (u,0)) (𝓝 (normalLift n hn a f (u,0)))
  rw [normalLift_axis]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (hlim.congr' he)

end KnotHolonomy.ContractRevision20261110.SourceNativeNonlinearLift
