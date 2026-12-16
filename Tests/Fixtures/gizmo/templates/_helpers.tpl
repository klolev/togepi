{{- define "gizmo.labels" -}}
app: {{ .Chart.Name }}
version: {{ .Chart.AppVersion | quote }}
{{- end }}
{{- define "gizmo.count" }}{{ if gt (int .) 0 }}{{ . }}{{ include "gizmo.count" (sub (int .) 1) }}{{ end }}{{ end }}
