import KnotHolonomy.ProofExecution20261113.OriginalParallelCartanGeneratorHasItsActualLocalCurvatureRows
import KnotHolonomy.ProofExecution20261113.LocalCartanCurvatureHasItsActualClosedScalarTrace
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

noncomputable section
open Set Bundle Manifold ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalParallelCartanCurvatureHasItsActualClosedScalarForm

universe u

def ExpectedOriginalParallelCartanCurvatureHasItsActualClosedScalarForm : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (A : ASDConfiguration.SmoothSU2Connection E)
      (P : ∀ q : ASDGeometry.Complement G, E.Fiber q →L[ℂ] E.Fiber q)
      (B : ASDClosedGraph.TwoForm E)
      (b : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (fun q => P q (s q))) →
      let J := fun q : ASDGeometry.Complement G =>
        Complex.I • ((2 : ℂ) • P q - ContinuousLinearMap.id ℂ (E.Fiber q))
      (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ∀ q v, A.val.val (fun p => J p (s p)) q v = J q (A.val.val s q v)) →
      ASDClosedGraph.CurvatureRepresents E A.val.val B →
      (∀ q v,
        b q v = -(LinearMap.trace ℂ (E.Fiber q)
          ((J q).comp (ASDAdjoint.AdjointFiber.toEnd _ (B q v))).toLinearMap).re / 2) →

      ∀ a : ASDGeometry.Complement G,
        let c := extChartAt (𝓡 4) a
        let φ := c.symm
        let dφ := fun z : Model 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z
        let α : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ) := fun z : Model 4 => (b (φ z)).compContinuousLinearMap (dφ z)
        ∃ U : Set (Model 4), IsOpen U ∧ c a ∈ U ∧ U ⊆ c.target ∧
          ContDiffOn ℝ ∞ α U ∧ ∀ z ∈ U, extDeriv α z = 0


open Filter

open private originalFiberSmooth
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

local notation "V" => Model 4
local notation "AltTwo" => V [⋀^Fin 2]→L[ℝ] ℝ

/-- Pair evaluations in the model basis determine the actual alternating map.
Continuity of the linear left inverse recovers its original normed topology. -/
private theorem pair_evaluations_give_smooth_two_form
    (U : Set V) (α : V → AltTwo)
    (h : ∀ v w : V, ContDiffOn ℝ ∞ (fun z => α z ![v,w]) U) :
    ContDiffOn ℝ ∞ α U := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let L : AltTwo →L[ℝ] (Fin 4 × Fin 4 → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      ContinuousAlternatingMap.apply ℝ V ℝ ![e i.1,e i.2]
  have hInjective : Function.Injective L := by
    intro f g hfg
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply e.ext_alternating
    intro i _
    have hPair : f ![e (i 0),e (i 1)] = g ![e (i 0),e (i 1)] :=
      congrFun hfg (i 0,i 1)
    have hArgs : ![e (i 0),e (i 1)] = fun j => e (i j) := by
      funext j
      fin_cases j <;> rfl
    rw [hArgs] at hPair
    exact hPair
  let R : (Fin 4 × Fin 4 → ℝ) →L[ℝ] AltTwo := L.toLinearMap.leftInverse.toContinuousLinearMap
  have hRecover (f : AltTwo) : R (L f) = f :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hInjective) f
  have hRead : ContDiffOn ℝ ∞ (fun z => L (α z)) U := by
    apply contDiffOn_pi.mpr
    intro i
    exact h (e i.1) (e i.2)
  refine (R.contDiff.comp_contDiffOn hRead).congr ?_
  intro z _
  exact (hRecover (α z)).symm

/-- Cyclic cancellation of the three smooth pair rows is the ordinary exterior
derivative of their original alternating two-form. -/
private theorem cyclic_pair_derivatives_give_exterior_closedness
    (U : Set V) (hU : IsOpen U) (α : V → AltTwo) (hα : ContDiffOn ℝ ∞ α U)
    (hCyc : ∀ z ∈ U, ∀ u v w : V,
      fderiv ℝ (fun y => α y ![v,w]) z u +
        fderiv ℝ (fun y => α y ![w,u]) z v +
        fderiv ℝ (fun y => α y ![u,v]) z w = 0) :
    ∀ z ∈ U, extDeriv α z = 0 := by
  intro z hz
  have hDiff := ((hα z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hSwap (v w : V) : (fun y => α y ![v,w]) = fun y => -(α y ![w,v]) := by
    funext y
    have h := (α y).toAlternatingMap.map_swap (![w,v]) (i := 0) (j := 1) (by decide)
    have hArgs : (![w,v] : Fin 2 → V) ∘ Equiv.swap 0 1 = ![v,w] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs] at h
    exact h
  apply ContinuousAlternatingMap.ext
  intro t
  have h0 : (0 : Fin 3).removeNth t = ![t 1,t 2] := by
    funext i
    fin_cases i <;> rfl
  have h1 : (1 : Fin 3).removeNth t = ![t 0,t 2] := by
    funext i
    fin_cases i <;> rfl
  have h2 : (2 : Fin 3).removeNth t = ![t 0,t 1] := by
    funext i
    fin_cases i <;> rfl
  rw [extDeriv_apply hDiff, Fin.sum_univ_three, h0, h1, h2, hSwap (t 0) (t 2)]
  norm_num [fderiv_fun_neg]
  exact hCyc z hz (t 0) (t 1) (t 2)

set_option maxHeartbeats 1000000 in
/-- The scalar two-form of the original native curvature is smooth and closed
after pullback by the same centred inverse chart. -/
theorem the_same_parallel_cartan_curvature_has_its_actual_closed_scalar_form :
    ExpectedOriginalParallelCartanCurvatureHasItsActualClosedScalarForm.{u} := by
  unfold ExpectedOriginalParallelCartanCurvatureHasItsActualClosedScalarForm
  intro K disk nu omega S G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := originalFiberSmooth E
  intro A P B b hP J hJParallel hB hb a c φ dφ α
  have complexConstantSection (r : ℂ) (t : ASDAdjoint.OriginalSection E)
      (ht : ASDAdjoint.SmoothOriginalSection E t) :
      ASDAdjoint.SmoothOriginalSection E (fun q => r • t q) := by
    intro q
    let e := trivializationAt SU2Model E.Fiber q
    have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt _ _ q
    apply (e.contMDiffAt_section_iff (IB := 𝓡 4) hq).mpr
    have hRead := (e.contMDiffAt_section_iff (IB := 𝓡 4) hq).mp (ht q)
    let L := ((r • ContinuousLinearMap.id ℂ SU2Model).restrictScalars ℝ)
    have hL : ContMDiff 𝓘(ℝ, SU2Model) 𝓘(ℝ, SU2Model) ∞ L :=
      L.contDiff.contMDiff
    apply (hL.contMDiffAt.comp q hRead).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
    change (e ⟨x,r • t x⟩).2 = r • (e ⟨x,t x⟩).2
    exact (e.linear ℂ hx).2 r (t x)
  have hJSmooth (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s) :
      ASDAdjoint.SmoothOriginalSection E (fun q => J q (s q)) := by
    let ps : ASDAdjoint.OriginalSection E := fun q => P q (s q)
    let t : ASDAdjoint.OriginalSection E := ps + ps - s
    have hPs : ASDAdjoint.SmoothOriginalSection E ps := hP s hs
    have ht : ASDAdjoint.SmoothOriginalSection E t := by
      unfold ASDAdjoint.SmoothOriginalSection at hPs hs ⊢
      exact (hPs.add_section hPs).sub_section hs
    have hEq : (fun q => J q (s q)) = fun q => Complex.I • t q := by
      funext q
      change Complex.I • ((2 : ℂ) • P q (s q) - s q) =
        Complex.I • (P q (s q) + P q (s q) - s q)
      rw [two_smul]
    rw [hEq]
    exact complexConstantSection Complex.I t ht
  obtain ⟨U, Γ, Jc, hU, hCenter, hSub, _, hΓ, hJc, _, hParallel, _, hRows⟩ :=
    OriginalParallelCartanGeneratorHasItsActualLocalCurvatureRows.the_original_parallel_cartan_generator_has_its_actual_local_curvature_rows
      S A J B b hJSmooth hJParallel hB hb a
  let F := fun (x v w : V) =>
    (fderiv ℝ Γ x v) w - (fderiv ℝ Γ x w) v + Γ x v * Γ x w - Γ x w * Γ x v
  let β := fun (x v w : V) =>
    -(LinearMap.trace ℂ SU2Model (Jc x * F x v w).toLinearMap).re / 2
  obtain ⟨hβ, _, hCyc⟩ :=
    LocalCartanCurvatureHasItsActualClosedScalarTrace.the_local_cartan_curvature_has_its_actual_closed_scalar_trace
      U hU Γ Jc hΓ hJc hParallel
  have hPair (v w : V) : EqOn (fun z => α z ![v,w]) (fun z => β z v w) U := by
    intro z hz
    have hArgs : (fun j => dφ z ((![v,w] : Fin 2 → V) j)) = ![dφ z v,dφ z w] := by
      funext i
      fin_cases i <;> rfl
    change b (φ z) (fun j => dφ z ((![v,w] : Fin 2 → V) j)) = β z v w
    rw [hArgs]
    exact (hRows z hz v w (0 : SU2Model)).2
  have hα : ContDiffOn ℝ ∞ α U :=
    pair_evaluations_give_smooth_two_form U α (fun v w => (hβ v w).congr (hPair v w))
  refine ⟨U, hU, hCenter, hSub, hα, cyclic_pair_derivatives_give_exterior_closedness U hU α hα ?_⟩
  intro z hz u v w
  have hDeriv (v w : V) :
      fderiv ℝ (fun y => α y ![v,w]) z = fderiv ℝ (fun y => β y v w) z := by
    have hGerm : (fun y => α y ![v,w]) =ᶠ[𝓝 z] fun y => β y v w := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact hPair v w hy
    exact hGerm.fderiv_eq
  rw [hDeriv v w, hDeriv w u, hDeriv u v]
  exact hCyc z hz u v w


end KnotHolonomy.ProofExecution20261113.OriginalParallelCartanCurvatureHasItsActualClosedScalarForm
