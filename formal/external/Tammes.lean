import SphereTasks.Part1TamCases
import SphereProofs.M159
import SphereProofs.M169
import SphereProofs.M177
import SphereProofs.M186
import SphereProofs.M187
import SphereProofs.M188
import SphereProofs.M189
import SphereProofs.M586
import SphereProofs.M587
import SphereProofs.M588
import SphereProofs.M590
import SphereProofs.M591

namespace Sphere.CodingCheck
open Sphere.Tasks

structure Inputs : Prop where
  m149 : M149
  m150 : M150
  m151 : M150 → M151
  m152 : M152
  m153 : M153
  m154 : M149 → M170 → M154
  m155 : M153 → M155
  m156 : M153 → M154 → M155 → M170 → M156
  m157 : M153 → M155 → M154 → M170 → M157
  m158 : M153 → M154 → M155 → M158
  m160 : M160
  m161 : M161
  m162 : M162
  m163 : M163
  m164 : M164
  m165 : M165
  m166 : M166
  m167 : M167
  m168 : M168
  m170 : M170
  m171 : M170 → M178 → M171
  m172 : M170 → M178 → M171 → M172
  m173 : M170 → M153 → M173
  m174 : M174
  m175 : M175
  m176 : M175 → M176
  m178 : M170 → M178
  m179 : M179
  m180 : M170 → M171 → M178 → M179 → M180
  m181 : M170 → M181
  m182 : M170 → M182
  m183 : M170 → M178 → M183
  m184 : M170 → M172 → M184
  m185 : M158 → M177 → M185
  m190 : M517 → M190
  m191 : M517 → M153 → M191
  m192 : M153 → M192

theorem five (reference : M517) (h : Inputs) :
    M586 ∧ M587 ∧ M588 ∧ M590 ∧ M591 := by
  have v150 : M150 := h.m150
  have v151 : M151 := h.m151 v150
  have v152 : M152 := h.m152
  have v159 : M159 := Sphere.Proofs.verifiedM159 v151 v152
  have v149 : M149 := h.m149
  have v170 : M170 := h.m170
  have v154 : M154 := h.m154 v149 v170
  have v153 : M153 := h.m153
  have v155 : M155 := h.m155 v153
  have v156 : M156 := h.m156 v153 v154 v155 v170
  have v157 : M157 := h.m157 v153 v155 v154 v170
  have v160 : M160 := h.m160
  have v161 : M161 := h.m161
  have v162 : M162 := h.m162
  have v163 : M163 := h.m163
  have v164 : M164 := h.m164
  have v165 : M165 := h.m165
  have v166 : M166 := h.m166
  have v167 : M167 := h.m167
  have v168 : M168 := h.m168
  have v169 : M169 := Sphere.Proofs.verifiedM169 v160 v161 v162 v163 v164 v165 v166 v167 v168
  have v178 : M178 := h.m178 v170
  have v171 : M171 := h.m171 v170 v178
  have v179 : M179 := h.m179
  have v180 : M180 := h.m180 v170 v171 v178 v179
  have v181 : M181 := h.m181 v170
  have v182 : M182 := h.m182 v170
  have v183 : M183 := h.m183 v170 v178
  have v172 : M172 := h.m172 v170 v178 v171
  have v184 : M184 := h.m184 v170 v172
  have v158 : M158 := h.m158 v153 v154 v155
  have v173 : M173 := h.m173 v170 v153
  have v174 : M174 := h.m174
  have v175 : M175 := h.m175
  have v176 : M176 := h.m176 v175
  have v177 : M177 := Sphere.Proofs.verifiedM177 v170 v173 v174 v176
  have v185 : M185 := h.m185 v158 v177
  have v186 : M186 := Sphere.Proofs.verifiedM186 v154 v155 v156 v157 v169 v180 v181 v182 v183 v184 v185
  have v187 : M187 := Sphere.Proofs.verifiedM187
  have v189 : M189 := Sphere.Proofs.verifiedM189 reference v186 v187
  have v586 : M586 := Sphere.Proofs.verifiedM586 v159 v189
  have v587 : M587 := Sphere.Proofs.verifiedM587 v159 v189
  have v190 : M190 := h.m190 reference
  have v191 : M191 := h.m191 reference v153
  have v588 : M588 := Sphere.Proofs.verifiedM588 reference v190 v191
  have v188 : M188 := Sphere.Proofs.verifiedM188 v150 v186 v187
  have v590 : M590 := Sphere.Proofs.verifiedM590 v159 v188
  have v192 : M192 := h.m192 v153
  have v591 : M591 := Sphere.Proofs.verifiedM591 v159 v188 v192
  exact ⟨v586, v587, v588, v590, v591⟩

#print axioms Sphere.CodingCheck.five
end Sphere.CodingCheck
