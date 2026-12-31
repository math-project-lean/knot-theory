import KnotHolonomy.ProofExecution20261113.S4SameNormalProjectedConnectionTrace
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped _root_.Topology BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4ActualNormalCoordinateVectorFields


private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B708:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_eb08d9169e42_B708_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

private theorem smooth_cutoff_on_subset {K C : Set S4}
    (hK : IsClosed K) (hC : IsOpen C) (hKC : K ⊆ C) :
    ∃ χ : S4 → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ ∧
      EqOn χ 1 K ∧ tsupport χ ⊆ C := by
  obtain ⟨U, hU, hKU, hUC⟩ := normal_exists_closure_subset hK hC hKC
  have hInterior : K ⊆ interior U := by rwa [hU.interior_eq]
  obtain ⟨χ, hχone, hχzero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 4) (n := ⊤) hK hInterior
  refine ⟨χ, χ.contMDiff.of_le (by simp), hχone.self_of_nhdsSet, ?_⟩
  have hSupp : Function.support (χ : S4 → ℝ) ⊆ U := by
    intro q hq
    by_contra hqU
    exact (Function.mem_support.mp hq) (hχzero q hqU)
  exact (closure_mono hSupp).trans hUC

private theorem cutoff_times_smooth_on {C : Set S4} (hC : IsOpen C)
    (χ : S4 → ℝ) (ψ : S4 → E5) (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ)
    (hSupp : tsupport χ ⊆ C) (hψ : ContMDiffOn (𝓡 4) 𝓘(ℝ, E5) ∞ ψ C) :
    ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ (fun q => χ q • ψ q) := by
  apply contMDiff_of_tsupport
  intro q hq
  have hqC : q ∈ C := hSupp (tsupport_smul_subset_left χ ψ hq)
  exact hχ.contMDiffAt.smul ((hψ q hqC).contMDiffAt (hC.mem_nhds hqC))

run_cmd recordBoundary "CLOSED_CAP_CUTOFF_AND_GLOBAL_AMBIENT_EXTENSION"

private theorem smooth_projected_input (F : S4 → E5)
    (hF : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ F) :
    ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (S4NativeProjectedConnection.tangentProjection q (F q))) := by
  let basis := EuclideanSpace.basisFun (Fin 5) ℝ
  let coefficient (a : Fin 5) (q : S4) : ℝ := basis.repr (F q) a
  let term (a : Fin 5) (q : S4) : TangentSpace (𝓡 4) q :=
    coefficient a q • S4NativeProjectedConnection.tangentProjection q (basis a)
  have hCoef (a : Fin 5) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (coefficient a) :=
    (EuclideanSpace.proj a : E5 →L[ℝ] ℝ).contMDiff.comp hF
  have hTerm (a : Fin 5) : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (term a q)) :=
    (hCoef a).smul_section (S4TwistedDiracSmooth.projected_constant_field_smooth (basis a))
  have hSum : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (∑ a : Fin 5, term a q)) :=
    ContMDiff.sum_section (s := Finset.univ) (fun a _ => hTerm a)
  have hValue (q : S4) : (∑ a : Fin 5, term a q) =
      S4NativeProjectedConnection.tangentProjection q (F q) := by
    calc
      _ = S4NativeProjectedConnection.tangentProjection q
        (∑ a : Fin 5, coefficient a q • basis a) := by simp only [map_sum, map_smul, term]
      _ = _ := congrArg (S4NativeProjectedConnection.tangentProjection q) (basis.sum_repr (F q))
  have hEq : (fun q : S4 => Bundle.TotalSpace.mk' E4 q (∑ a : Fin 5, term a q)) =
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (S4NativeProjectedConnection.tangentProjection q (F q))) :=
    funext fun q => congrArg (Bundle.TotalSpace.mk' E4 q) (hValue q)
  rwa [← hEq]

private theorem smooth_ambient_readout (W : S4NativeProjectedConnection.NativeVectorField)
    (hW : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (W q))) :
    ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ (S4NativeProjectedConnection.ambientField W) := by
  have hIncl : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ ((↑) : S4 → E5) :=
    contMDiff_coe_sphere (E := E5) (n := 4) (m := ∞)
  exact (contMDiff_snd_tangentBundle_modelSpace E5 𝓘(ℝ, E5) (n := ∞)).comp
    ((hIncl.contMDiff_tangentMap (by simp)).comp hW)

run_cmd recordBoundary "SMOOTH_NATIVE_PROJECTED_FIELD_AND_ACTUAL_AMBIENT_READOUT"

theorem the_actual_normal_coordinate_fields_extend_smoothly_and_commute_on_the_same_smaller_cap :
  ∀ (p : S4),
  let V := (ℝ ∙ (p : E5))ᗮ;
  ∀ (e : E4 ≃ₗᵢ[ℝ] V) (N : E4 → S4),
    (∀ z : E4, (N z : E5) = Real.cos ‖z‖ • (p : E5) + Real.sinc ‖z‖ • ((e z : V) : E5)) →
  ∀ (r : ℝ), 0 < r → r < Real.pi / 2 →
  let B := Metric.ball (0 : E4) r;
  let C := N '' B;
  ∀ (L : S4 → E4), IsOpen C → ContMDiffOn (𝓡 4) 𝓘(ℝ,E4) ∞ L C →
    (∀ z ∈ B, L (N z) = z) →
  let b := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let D := fun x : E4 => fderiv ℝ (fun z : E4 => (N z : E5)) x;
  let G : E4 → Matrix (Fin 4) (Fin 4) ℝ := fun x i j => inner ℝ (D x (b i)) (D x (b j));
  let gi := fun (i j : Fin 4) (x : E4) => (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (G x)) i j;
  let d := fun (i : Fin 4) (f : E4 → ℝ) (x : E4) => fderiv ℝ f x (b i);
  let Γ := fun (k i j : Fin 4) (x : E4) => (1 / 2 : ℝ) * ∑ l : Fin 4,
    gi k l x * (d i (fun z => G z j l) x + d j (fun z => G z i l) x - d l (fun z => G z i j) x);
  let col := fun (i : Fin 4) (y : E4) => S4NativeProjectedConnection.tangentProjection (N y) (D y (b i));
  ∀ x ∈ B,
  let r₀ := (‖x‖ + r) / 2;
  let B₀ := Metric.ball (0 : E4) r₀;
  0 < r₀ ∧ r₀ < r ∧ x ∈ B₀ ∧
  ∃ W : Fin 4 → S4NativeProjectedConnection.NativeVectorField,
    (∀ j, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (W j q))) ∧
    (∀ j, ContMDiff (𝓡 4) 𝓘(ℝ,E5) ∞ (S4NativeProjectedConnection.ambientField (W j))) ∧
    (∀ y ∈ B₀, ∀ j, W j (N y) = col j y) ∧
    (∀ y ∈ B₀, ∀ i j,
      S4NativeProjectedConnection.projectedConnection (W j) (N y) (col i y) =
        ∑ k : Fin 4, Γ k i j y • col k y) ∧
    (∀ y ∈ B₀, ∀ i j, _root_.VectorField.mlieBracket (𝓡 4) (W i) (W j) (N y) = 0) := by
  intro p V e N hN r hr hrπ B C L hOpen hL hInv b D G gi d Γ col x hx r₀ B₀
  have hxr : ‖x‖ < r := by
    simpa only [B, Metric.mem_ball, dist_zero_right] using hx
  have hr₀ : 0 < r₀ := by
    dsimp only [r₀]
    linarith [norm_nonneg x]
  have hSmall : r₀ < r := by dsimp only [r₀]; linarith
  have hx₀ : x ∈ B₀ := by
    change dist x 0 < (‖x‖ + r) / 2
    rw [dist_zero_right]
    linarith
  have hB₀B : B₀ ⊆ B := Metric.ball_subset_ball hSmall.le
  have hJet :=
    S4SameNormalProjectedConnectionTrace.the_actual_normal_chart_has_the_same_projected_levi_civita_connection_and_trace.{0}
      p e N hN r₀ hr₀ (hSmall.trans hrπ)
  have hNdiff : ContMDiff 𝓘(ℝ, E4) (𝓡 4) ∞ N := hJet.1
  let K : Set S4 := N '' Metric.closedBall (0 : E4) r₀
  have hK : IsCompact K := (isCompact_closedBall (0 : E4) r₀).image hNdiff.continuous
  have hKC : K ⊆ C := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, Metric.closedBall_subset_ball hSmall hy, rfl⟩
  obtain ⟨χ, hχ, hχone, hχsupp⟩ := smooth_cutoff_on_subset hK.isClosed hOpen hKC
  have hD : ContDiff ℝ ∞ D := by
    have hIncl : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ ((↑) : S4 → E5) :=
      contMDiff_coe_sphere (E := E5) (n := 4) (m := ∞)
    have hAmbient : ContDiff ℝ ∞ (fun y : E4 => (N y : E5)) :=
      (hIncl.comp hNdiff).contDiff
    exact hAmbient.fderiv_right (m := ∞) (by simp)
  let F (j : Fin 4) (q : S4) : E5 := χ q • D (L q) (b j)
  have hF (j : Fin 4) : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ (F j) :=
    cutoff_times_smooth_on hOpen χ (fun q => D (L q) (b j)) hχ hχsupp
      ((hD.contMDiff.comp_contMDiffOn hL).clm_apply contMDiffOn_const)
  let W : Fin 4 → S4NativeProjectedConnection.NativeVectorField :=
    fun j q => S4NativeProjectedConnection.tangentProjection q (F j q)
  have hW (j : Fin 4) : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (W j q)) :=
    smooth_projected_input (F j) (hF j)
  have hAmbient (j : Fin 4) : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞
      (S4NativeProjectedConnection.ambientField (W j)) := smooth_ambient_readout (W j) (hW j)
  have hMatch (y : E4) (hy : y ∈ B₀) (j : Fin 4) : W j (N y) = col j y := by
    have hyK : N y ∈ K := ⟨y, Metric.ball_subset_closedBall hy, rfl⟩
    have hOne : χ (N y) = 1 := hχone hyK
    change S4NativeProjectedConnection.tangentProjection (N y) (χ (N y) • D (L (N y)) (b j)) =
      S4NativeProjectedConnection.tangentProjection (N y) (D y (b j))
    rw [hOne, one_smul, hInv y (hB₀B hy)]
  run_tac do liftM (recordBoundary "MATCH_ON_THE_SAME_SMALLER_NORMAL_BALL")
  have hCov (y : E4) (hy : y ∈ B₀) (i j : Fin 4) :
      S4NativeProjectedConnection.projectedConnection (W j) (N y) (col i y) =
        ∑ k : Fin 4, Γ k i j y • col k y :=
    hJet.2.2.2.2.1 y hy i j (W j) ((hAmbient j).mdifferentiableAt (by simp))
      (fun z hz => hMatch z hz j)
  have hΓ (k i j : Fin 4) (y : E4) : Γ k i j y = Γ k j i y := by
    have hG : (fun z : E4 => G z i j) = fun z : E4 => G z j i := by
      funext z
      exact real_inner_comm _ _
    change (1 / 2 : ℝ) * (∑ l : Fin 4,
        gi k l y * (d i (fun z => G z j l) y + d j (fun z => G z i l) y - d l (fun z => G z i j) y)) =
      (1 / 2 : ℝ) * (∑ l : Fin 4,
        gi k l y * (d j (fun z => G z i l) y + d i (fun z => G z j l) y - d l (fun z => G z j i) y))
    apply congrArg (fun t : ℝ => (1 / 2 : ℝ) * t)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hG, add_comm (d i (fun z => G z j l) y) (d j (fun z => G z i l) y)]
  refine ⟨hr₀, hSmall, hx₀, W, hW, hAmbient, hMatch, hCov, ?_⟩
  intro y hy i j
  have hTorsion := S4NativeProjectedConnection.round_torsion_free (W i) (W j) (N y)
    ((hW i).mdifferentiableAt (by simp)) ((hW j).mdifferentiableAt (by simp))
  rw [hMatch y hy i, hMatch y hy j, hCov y hy i j, hCov y hy j i] at hTorsion
  have hSum : (∑ k : Fin 4, Γ k i j y • col k y) =
      ∑ k : Fin 4, Γ k j i y • col k y :=
    Finset.sum_congr rfl (fun k _ => congrArg (fun a : ℝ => a • col k y) (hΓ k i j y))
  rw [hSum, sub_self] at hTorsion
  exact hTorsion.symm

run_cmd recordBoundary "SAME_CHRISTOFFELS_AND_ACTUAL_ZERO_BRACKET"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualNormalCoordinateVectorFields
