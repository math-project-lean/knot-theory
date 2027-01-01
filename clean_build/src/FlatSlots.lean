import K036CapSquareReads
import RetainRead
import RetainedMass
import CylinderReturnSD
import CapsFromCylinder
import CutNaturality
import SlotLift
noncomputable section
namespace Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeInvariantSmoothing NativePositiveWeights P036OriginalTargetDensity
open P053N12OriginalChannelDifferential P043ChannelMeasureTransport
open Filter Set
open scoped BigOperators ContDiff Topology RealInnerProductSpace InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2180000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 10300
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (C : LocalConnectionCoefficients A V)
  (g : NativeMetricData A) (H : NativeHodgeTwoData A V) (i : A.Chart) (x : A.Model)
  (S : OriginalNativeAnalyticChannel) (j : S.atlas.Chart) (y : S.atlas.Model)
  (L : A.Model ≃L[ℝ] S.atlas.Model) (J : S.colour j ≃ₗᵢ[ℝ] V i)

local notation "SA" => S.atlas
local notation "SW" => coreEquiv (S.ordered 1).toNativeLinearTransport S.weight
local notation "i1" => NativeOrdered A.dimension 1 (V i)
local notation "j1" => NativeOrdered (SA).dimension 1 (S.colour j)
local notation "jy" => (SA).projection j y
local notation "pS" => (SA).projection j
local notation "pair" => (Fin 2 → A.Model) → (V i × V i)

theorem slot_derivative
    (hy : y ∈ (SA).domain j)
    (φ : A.Model → (SA).Model)
    (k w : A.Model → ℝ) (s : S.SourceCore) (r : A.Model → i1)
    (hyx : φ x = y)
    (hφ : ContDiffAt ℝ ∞ φ x)
    (hk : DifferentiableAt ℝ k x)
    (hd : DifferentiableAt ℝ r x)
    (hL : fderiv ℝ φ x = L.toContinuousLinearMap)
    (hcol : ∀ v u, C.coefficient i x v u = 0)
    (hcol' : ∀ v u, S.connection.coefficient j y v u = 0)
    (hmet : ∀ v u, L (C.christoffel i x v u) =
      fderiv ℝ (fderiv ℝ φ) x v u + S.connection.christoffel j y (L v) (L u))
    (hw : ∀ᶠ z in 𝓝 x, k z ≠ 0 → w z = S.weight.val (pS (φ z)))
    (he : ∀ᶠ z in 𝓝 x, ∀ v, r z ![v] =
      w z • k z • J (s.val j (φ z) ![fderiv ℝ φ z v])) :
    ∀ v u, J.symm (orderedCovariantTensor C i r x ![v,u]) =
      k x • orderedCovariantTensor S.connection j (((SW) s).val j) y ![L v,L u] +
      fderiv ℝ k x v • (((SW) s).val j y ![L u]) := by
  subst y
  let U := ((SW) s).val j
  let T := fun _ : A.Model => J.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hT : DifferentiableAt ℝ T x := differentiableAt_const _
  have h₀ : DifferentiableAt ℝ φ x := hφ.differentiableAt (by simp)
  have h₀' : DifferentiableAt ℝ (fderiv ℝ φ) x := (hφ.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ U (φ x) :=
    ((NativeCompactCore.core_smooth ((SW) s) j).differentiableOn (by simp)).differentiableAt
      (((SA).domain_open j).mem_nhds hy)
  let E : i1 →L[ℝ] A.Model →L[ℝ] V i := asLine
  let F : j1 →L[ℝ] (SA).Model →L[ℝ] S.colour j := asLine
  have h₁ : DifferentiableAt ℝ (fun z => asLine (r z)) x := E.differentiableAt.comp x hd
  have h₂ : DifferentiableAt ℝ (fun z => asLine (U z)) (φ x) := F.differentiableAt.comp (φ x) hs
  have h₃ : ∀ᶠ z in 𝓝 x, ∀ v, T z (asLine (r z) v) =
      k z • asLine (U (φ z)) (fderiv ℝ φ z v) := by
    filter_upwards [hw,he] with z hz hez
    intro v
    rw [asLine_apply,asLine_apply]
    change J.symm (r z ![v]) = k z • S.weight.val (pS (φ z)) • s.val j (φ z) ![fderiv ℝ φ z v]
    rw [hez,map_smul,map_smul,J.symm_apply_apply,smul_comm (w z) (k z)]
    by_cases h : k z = 0
    · simp only [h,zero_smul]
    rw [hz h]
  intro v u
  have hm (b a) : T x (C.coefficient i x b a) =
      fderiv ℝ T x b a + S.connection.coefficient j (φ x) (L b) (T x a) := by
    simp only [T,hcol,hcol',fderiv_const_apply,ContinuousLinearMap.zero_apply,map_zero,add_zero]
  have h := read_connection h₀ h₀' hT hk h₁ h₂ h₃
    (C.coefficient i x) (S.connection.coefficient j (φ x))
    (C.christoffel i x) (S.connection.christoffel j (φ x))
    (by rw [hL]; exact hm) (by rw [hL]; exact hmet) v u
  rw [hL] at h
  rw [covariant_asLine C i r x hd, covariant_asLine S.connection j U (φ x) hs]
  simp only [asLine_apply] at h ⊢
  exact h

theorem slot_flat
    (CL : NativeAdjointLaws S.atlas S.atlasLaws S.colour S.adjoint)
    (hx : x ∈ A.domain i) (hy : y ∈ (SA).domain j)
    (e : Fin (SA).dimension ≃ Fin A.dimension)
    (hg : ∀ v u, S.metric.tensor j y (L v) (L u) = g.tensor i x v u)
    (hstar : StarCopy H i x S.hodge j y L J)
    (φ : A.Model → (SA).Model)
    (k w : A.Model → ℝ) (s : S.SourceCore) (r : A.Model → i1) (t : pair)
    (hyx : φ x = y)
    (hφ : ContDiffAt ℝ ∞ φ x)
    (hk : DifferentiableAt ℝ k x) (hf : ∀ z, 0 ≤ k z)
    (hd : DifferentiableAt ℝ r x)
    (hL : fderiv ℝ φ x = L.toContinuousLinearMap)
    (hcol : ∀ v u, C.coefficient i x v u = 0)
    (hcol' : ∀ v u, S.connection.coefficient j y v u = 0)
    (hmet : ∀ v u, L (C.christoffel i x v u) =
      fderiv ℝ (fderiv ℝ φ) x v u + S.connection.christoffel j y (L v) (L u))
    (hw : ∀ᶠ z in 𝓝 x, k z ≠ 0 → w z = S.weight.val (pS (φ z)))
    (he : ∀ᶠ z in 𝓝 x, ∀ v, r z ![v] =
      w z • k z • J (s.val j (φ z) ![fderiv ℝ φ z v]))
    (hobs : ∀ v, t v = k x • (J ((nativeCore S CL s).1.val j y Fin.elim0),
      J ((nativeCore S CL s).2.val.val j y (fun a => L (v a))))) :
    SlotSymbol g H i x (project g H i x ((w x)⁻¹ • orderedCovariantTensor C i r x))
      t (fderiv ℝ k x) (sourceEnergy S 0 s (jy)) := by
  let a : i1 := J.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    ((s.val j y).compContinuousLinearMap (fun _ => L.toContinuousLinearMap))
  have ha (v : A.Model) : a ![v] = J (s.val j y ![L v]) := by
    change J (s.val j y (fun k => L (![v] k))) = _
    have hh : (fun k : Fin 1 => L (![v] k)) = ![L v] := by funext b; fin_cases b; rfl
    rw [hh]
  refine ⟨a,?_,?_⟩
  · let Q := (w x)⁻¹ • orderedCovariantTensor C i r x
    let P := (S.weight.val (jy))⁻¹ • orderedCovariantTensor S.connection j (((SW) s).val j) y
    have hp : observe S j y (nativeCore S CL s) = project S.metric S.hodge j y P :=
      projected S.connection S.metric S.hodge j y S.atlasLaws CL S.reference_smooth
        S.lc_smooth S.actual_first_covariant (S.ordered 0) (S.ordered 1) (S.ordered 2)
        S.alternating2 S.hodgeLaws S.weight s hy
    have hzero (h : k x = 0) : fderiv ℝ k x = 0 := by
      have hh : IsLocalMin k x := Filter.Eventually.of_forall fun z => h.le.trans (hf z)
      exact hh.fderiv_eq_zero
    have hdr := slot_derivative C i x S j y L J hy φ k w s r hyx hφ hk hd hL hcol hcol' hmet hw he
    have hw' : k x ≠ 0 → w x = S.weight.val (jy) := by rw [←hyx]; exact hw.self_of_nhds
    have hread (v u : A.Model) :
        (Q - firstProduct (fderiv ℝ k x) a) ![v,u] = J ((k x • P) ![L v,L u]) := by
      rw [ContinuousMultilinearMap.sub_apply,firstProduct_apply]
      have hh : (fun l : Fin 1 => ![v,u] l.succ) = ![u] := by funext b; fin_cases b; rfl
      rw [hh,ha]
      exact normalize_line J (s.val j y ![L u]) _ _ _ _ _ _ (S.weight.pos _) hw'
        (fun h => by rw [hzero h]; rfl) (hdr v u)
    have hmove := projection_copy g H i x S.metric S.hodge j y L J hx hy e hg hstar _ _ hread
    rw [map_sub,map_smul (project S.metric S.hodge j y) (k x) P,←hp,Prod.smul_fst,Prod.smul_snd,
        map_smul J,map_smul (P030GG42Retained.alternatingPullbackEquiv 2 L J)] at hmove
    have hplus := sub_eq_iff_eq_add.mp hmove
    rw [add_comm] at hplus
    have hsub := sub_eq_iff_eq_add.mpr hplus
    intro v
    rw [hobs]
    k036_done congrArg (fun b : V i × NativeAlternating A.dimension 2 (V i) => (b.1,b.2 v)) hsub
  · rw [source_zero_energy S s j y hy]
    symm
    apply slot_value_copy (V:=V) g i x S j y L.symm J.symm hy hx e.symm _ (s.val j y) a
    · intro v
      rw [ha,L.apply_symm_apply,J.symm_apply_apply]
    · intro v u
      rw [← hg,L.apply_symm_apply,L.apply_symm_apply]

#print axioms slot_derivative
#print axioms slot_flat
end Knot036.Cutoff
end
