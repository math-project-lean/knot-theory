import P043NativeMultiplierEnergy
import P026NativeLCOperator
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02AllOrderedMetricArrow

/-! Intrinsic scalar covariant jet energies for the actual metric LC.
The scalar value is not packaged as a rank-three adjoint fibre. Naturality
uses the already proved native LC transformation directly. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open Set Function Filter
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeScalarJets
open NativeFiniteJets P026LC P026TensorAllSlots P043NativeTensorAlgebra
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (g : NativeMetricData A)

def field (rho : M → ℝ) (k : ℕ) (i : A.Chart) :=
  jet (nativeLC A g i) (0 : A.Model → A.Model →L[ℝ] ℝ →L[ℝ] ℝ)
    (scalarSeed (fun z => rho (A.projection i z))) k

theorem field_smooth (rho : M → ℝ)
    (hrho : ∀ i, ContDiffOn ℝ ∞ (fun z => rho (A.projection i z)) (A.domain i))
    (k : ℕ) (i : A.Chart) : ContDiffOn ℝ ∞ (field A g rho k i) (A.domain i) :=
  jet_smoothOn (nativeLC A g i) (0 : A.Model → A.Model →L[ℝ] ℝ →L[ℝ] ℝ)
    (scalarSeed (fun z => rho (A.projection i z)))
    (A.domain_open i) (nativeLC_smooth A g i) contDiffOn_const
    (scalarSeed_smoothOn _ (hrho i)) k

theorem derivative_arrow {r : ℕ}
    (a : A.Arrow) (z : A.Model) (hz : z ∈ A.arrowDomain a)
    (s t : A.Model → NativeOrdered A.dimension r ℝ)
    (hs : ContDiffOn ℝ ∞ s (A.domain (A.sourceChart a)))
    (ht : ContDiffOn ℝ ∞ t (A.domain (A.targetChart a)))
    (hread : ∀ y ∈ A.arrowDomain a, ∀ b : Fin r → A.Model,
      t (A.arrow a y) (fun j => A.derivative a y (b j)) = s y b)
    (b : Fin (r+1) → A.Model) :
    derivative (nativeLC A g (A.targetChart a)) (0 : A.Model → A.Model →L[ℝ] ℝ →L[ℝ] ℝ)
        t (A.arrow a z) (fun j => A.derivative a z (b j)) =
      derivative (nativeLC A g (A.sourceChart a)) (0 : A.Model → A.Model →L[ℝ] ℝ →L[ℝ] ℝ)
        s z b := by
  have hf := (A.arrow_smooth a).contDiffAt ((A.arrowDomain_open a).mem_nhds hz)
  have h := direction_natural (nativeLC A g (A.sourceChart a)) (nativeLC A g (A.targetChart a))
    (0 : A.Model → A.Model →L[ℝ] ℝ →L[ℝ] ℝ) (0 : A.Model → A.Model →L[ℝ] ℝ →L[ℝ] ℝ)
    (A.arrow a) (fun _ => ContinuousLinearMap.id ℝ ℝ) s t z (b 0) (Fin.tail b)
    (hf.differentiableAt (by simp))
    ((hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp))
    (differentiableAt_const _)
    ((hs.contDiffAt ((A.domain_open _).mem_nhds (A.arrowDomain_subset a hz))).differentiableAt (by simp))
    ((ht.contDiffAt ((A.domain_open _).mem_nhds (A.arrow_mem a z hz))).differentiableAt (by simp))
    (by
      filter_upwards [(A.arrowDomain_open a).mem_nhds hz] with y hy
      intro v
      simpa only [native_arrow_fderiv A a y hy, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.id_apply] using hread y hy v)
    (by intro v; simp)
    (nativeLC_change A g a z hz (b 0))
  simpa +unfoldPartialApp only [derivative, ContinuousLinearMap.uncurryLeft_apply,
    native_arrow_fderiv A a z hz, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.id_apply, Fin.tail] using h

theorem field_arrow (rho : M → ℝ)
    (hrho : ∀ i, ContDiffOn ℝ ∞ (fun z => rho (A.projection i z)) (A.domain i))
    (k : ℕ) : ∀ (a : A.Arrow) (z : A.Model), z ∈ A.arrowDomain a →
    ∀ v : Fin (0+k) → A.Model,
      field A g rho k (A.targetChart a) (A.arrow a z) (fun j => A.derivative a z (v j)) =
        field A g rho k (A.sourceChart a) z v := by
  induction k with
  | zero =>
    intro a z hz v
    change rho (A.projection (A.targetChart a) (A.arrow a z)) =
      rho (A.projection (A.sourceChart a) z)
    rw [A.arrow_projection a z hz]
  | succ k ih =>
    intro a z hz v
    exact derivative_arrow A g a z hz (field A g rho k (A.sourceChart a))
      (field A g rho k (A.targetChart a)) (field_smooth A g rho hrho k _)
      (field_smooth A g rho hrho k _) (fun y hy v => ih a y hy v) v

def energy (rho : M → ℝ) (k : ℕ) (i : A.Chart) (z : A.Model) : ℝ :=
  nativeOrderedPairing (V := fun _ => ℝ) g i z (field A g rho k i z) (field A g rho k i z)

theorem energy_eq_coefficients (rho : M → ℝ) (k : ℕ) (i : A.Chart) (z : A.Model)
    (hz : z ∈ A.domain i) :
    energy A g rho k i z = coefficientEnergy (Geometry.GG37.nativeMetricFrame A g i z)
      (field A g rho k i z) :=
  (nativeOrderedEnergy_eq_intrinsic (V := fun _ => ℝ) g i z hz (field A g rho k i z)).symm

theorem energy_nonneg (rho : M → ℝ) (k : ℕ) (i : A.Chart) (z : A.Model)
    (hz : z ∈ A.domain i) : 0 ≤ energy A g rho k i z := by
  rw [energy_eq_coefficients A g rho k i z hz]
  exact coefficientEnergy_nonneg _ _

theorem energy_smooth (rho : M → ℝ)
    (hrho : ∀ i, ContDiffOn ℝ ∞ (fun z => rho (A.projection i z)) (A.domain i))
    (k : ℕ) (i : A.Chart) : ContDiffOn ℝ ∞ (energy A g rho k i) (A.domain i) :=
  nativeOrderedPairing_smooth (V := fun _ => ℝ) g i _ _
    (field_smooth A g rho hrho k i) (field_smooth A g rho hrho k i)

theorem energy_arrow (rho : M → ℝ)
    (hrho : ∀ i, ContDiffOn ℝ ∞ (fun z => rho (A.projection i z)) (A.domain i))
    (k : ℕ) (a : A.Arrow) (z : A.Model) (hz : z ∈ A.arrowDomain a) :
    energy A g rho k (A.targetChart a) (A.arrow a z) =
      energy A g rho k (A.sourceChart a) z := by
  let e := Geometry.GG37.nativeMetricFrame A g (A.sourceChart a) z
  let f := fun j => A.derivative a z (e j)
  have he := Geometry.GG37.nativeMetricFrame_orthonormal A g (A.sourceChart a) z
    (A.arrowDomain_subset a hz)
  have hf (j l : Fin A.dimension) :
      g.tensor (A.targetChart a) (A.arrow a z) (f j) (f l) = if j=l then 1 else 0 :=
    (g.arrow_covariant a z hz (e j) (e l)).trans (he j l)
  unfold energy
  rw [←pairing_in_any_actual_orthonormalFrame (V := fun _ => ℝ) g (A.targetChart a)
    (A.arrow a z) f hf,
    ←pairing_in_any_actual_orthonormalFrame (V := fun _ => ℝ) g (A.sourceChart a) z e he]
  apply Finset.sum_congr rfl
  intro w hw
  change inner ℝ (field A g rho k (A.targetChart a) (A.arrow a z)
      (fun j => A.derivative a z (e (w j))))
      (field A g rho k (A.targetChart a) (A.arrow a z)
        (fun j => A.derivative a z (e (w j)))) = _
  rw [field_arrow A g rho hrho k a z hz]

#print axioms field_arrow
#print axioms energy_arrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeScalarJets
end
