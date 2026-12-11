import OMAStatements.S_mo_388801

-- Earlier proof: https://github.com/lefttosolve2/open-math-agents/blob/4edb82ec75e3d637469ca64c429a4b270689dce3/proofs/mo-388801.lean

open scoped BigOperators
open OMA.S_mo_388801

namespace MO388801

def edges : Finset (Fin 3 → Fin 3) := {id}

theorem incident (v : Fin 3) :
    edges.filter (fun e => v ∈ Finset.univ.image e) = edges := by
  simp [edges]

theorem ordered : ∀ e ∈ edges, StrictMono e := by
  simpa [edges] using (strictMono_id : StrictMono (@id (Fin 3)))

theorem degree (v : Fin 3) :
    (edges.filter (fun e => v ∈ Finset.univ.image e)).card = 1 := by
  rw [incident]
  simp [edges]

theorem eigen_one : Eigen edges 1 := by
  refine ⟨fun _ => 1, ⟨0, one_ne_zero⟩, ?_⟩
  intro v
  rw [incident]
  simp [edges]

theorem eigen_bound {z : ℂ} (hz : Eigen edges z) : ‖z‖ ≤ 1 := by
  obtain ⟨x, ⟨v, hv⟩, hx⟩ := hz
  -- At a coordinate of maximal norm the product of the other entries
  -- is bounded by the square of that norm.
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖) Finset.univ_nonempty
  have hpos : 0 < ‖x i‖ := (norm_pos_iff.mpr hv).trans_le (hi v (Finset.mem_univ _))
  have he := hx i
  rw [incident] at he
  simp [edges, Finset.filter_ne'] at he
  apply (mul_le_mul_iff_left₀ (pow_pos hpos 2)).mp
  rw [one_mul, ← norm_pow, ← norm_mul, ← he, norm_prod, norm_pow]
  calc
    _ ≤ ∏ _j ∈ Finset.univ.erase i, ‖x i‖ := by
      exact Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => hi j (Finset.mem_univ _))
    _ = ‖x i‖ ^ 2 := by simp

theorem radius : IsRadius edges 1 := by
  exact ⟨⟨1, eigen_one, norm_one⟩, fun _ hz => eigen_bound hz⟩

def row (j v : Fin 3) : ℂ := if v = j then 1 else 0

theorem row_norm (j : Fin 3) : UniformL2 (row j) = Real.sqrt (1 / 3) := by
  have entry (v : Fin 3) : ‖row j v‖ ^ 2 = (if v = j then 1 else 0 : ℝ) := by
    by_cases hv : v = j <;> simp [row, hv]
  simp [UniformL2, entry]

theorem violation :
    ¬ (‖∑ e ∈ edges, ∏ j, row j (e j)‖ ≤ (1 : ℝ) * 3 * ∏ j, UniformL2 (row j)) := by
  intro h
  let s := Real.sqrt (1 / 3 : ℝ)
  have hs : s ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hdiag (j : Fin 3) : row j j = 1 := by simp [row]
  have hle : 1 ≤ 3 * s ^ 3 := by
    simpa [edges, row_norm, hdiag, s] using h
  have hc : 3 * s ^ 3 = s := by linear_combination 3 * s * hs
  rw [hc] at hle
  nlinarith only [hle, hs, sq_nonneg (s - 1)]

end MO388801

open MO388801 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_388801.main) := by
  intro h
  exact violation (h 3 3 1 (by decide) (by decide) edges ordered degree 1 radius row)
